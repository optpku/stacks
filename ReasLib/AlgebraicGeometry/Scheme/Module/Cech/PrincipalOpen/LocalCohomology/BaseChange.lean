module

public import ReasLib.AlgebraicGeometry.Scheme.Module.Cech.PrincipalOpen.LocalCohomology.BaseChange.RestrictedPullback
public import ReasLib.AlgebraicGeometry.Scheme.Module.Cech.PrincipalOpen.LocalCohomology.BaseChange.DerivedSupport
public import ReasLib.AlgebraicGeometry.Scheme.Module.Cech.PrincipalOpen.LocalCohomology.BaseChange.CechComparison

@[expose] public section

/-! # Čech classes and fundamental class maps under base change -/

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits ComplexShape TopologicalSpace
open SheafOfModules.ClosedSubset
open AlgebraicGeometry.RingedSpace.ModuleDerived.Cohomology

noncomputable section
universe u

namespace ModuleCech.BaseChange

/-- Pullback preserves the top Čech numerator term before passage to cycles and homology. -/
theorem numeratorTerm_pullback {X X' : Scheme.{u}} (g : X' ⟶ X) {c : ℕ}
    (f : Fin c → Γ(X, ⊤)) (ℱ : X.Modules) :
    (RingedSpace.Hom.pullback g.toLRSHom.toShHom).map
          (ModuleCech.LocalCohomology.numeratorTerm f ℱ) ≫
        (Scheme.Modules.toRingedSpace X').map ((complexMap g f ℱ).f c) =
      ModuleCech.LocalCohomology.numeratorTerm
        (fun i ↦ g.appTop.hom (f i)) ((Scheme.Modules.pullback g).obj ℱ) := sorry

/-- Compatible coefficient, quotient, and Čech pullback maps carry the quotient-descended top
Čech numerator class through a commutative square. -/
theorem cechClass_commSq_of_numerator {X X' : Scheme.{u}} (g : X' ⟶ X) {c : ℕ}
    (f : Fin c → Γ(X, ⊤)) (ℱ : X.Modules)
    (coefficientPullback :
      (RingedSpace.Hom.pullback g.toLRSHom.toShHom).obj
          ((Scheme.Modules.toRingedSpace X).obj ℱ) ⟶
        (Scheme.Modules.toRingedSpace X').obj ((Scheme.Modules.pullback g).obj ℱ))
    (quotientPullback :
      (RingedSpace.Hom.pullback g.toLRSHom.toShHom).obj
          ((ModuleCech.LocalCohomology.quotientFunctor f).obj ℱ) ⟶
        (ModuleCech.LocalCohomology.quotientFunctor
          (fun i ↦ g.appTop.hom (f i))).obj ((Scheme.Modules.pullback g).obj ℱ))
    (cechPullback :
      (RingedSpace.Hom.pullback g.toLRSHom.toShHom).obj
          ((ModuleCech.LocalCohomology.cechCohomologyFunctor f).obj ℱ) ⟶
        (ModuleCech.LocalCohomology.cechCohomologyFunctor
          (fun i ↦ g.appTop.hom (f i))).obj ((Scheme.Modules.pullback g).obj ℱ))
    (quotientProjectionSq :
      CommSq
        ((RingedSpace.Hom.pullback g.toLRSHom.toShHom).map
          ((ModuleCech.LocalCohomology.quotientProjection f).app ℱ))
        coefficientPullback quotientPullback
        ((ModuleCech.LocalCohomology.quotientProjection
          (fun i ↦ g.appTop.hom (f i))).app ((Scheme.Modules.pullback g).obj ℱ)))
    (numeratorClassSq :
      CommSq
        ((RingedSpace.Hom.pullback g.toLRSHom.toShHom).map
          ((ModuleCech.LocalCohomology.numeratorClass f).app ℱ))
        coefficientPullback cechPullback
        ((ModuleCech.LocalCohomology.numeratorClass
          (fun i ↦ g.appTop.hom (f i))).app ((Scheme.Modules.pullback g).obj ℱ))) :
    CommSq
      ((RingedSpace.Hom.pullback g.toLRSHom.toShHom).map
        ((ModuleCech.LocalCohomology.cechClass f).app ℱ))
      quotientPullback cechPullback
      ((ModuleCech.LocalCohomology.cechClass
        (fun i ↦ g.appTop.hom (f i))).app ((Scheme.Modules.pullback g).obj ℱ)) := by
  let P := RingedSpace.Hom.pullback g.toLRSHom.toShHom
  haveI : Epi (P.map ((ModuleCech.LocalCohomology.quotientProjection f).app ℱ)) := by
    change Epi (P.map (cokernel.π (ModuleCech.LocalCohomology.sectionMultiplication f ℱ)))
    infer_instance
  constructor
  apply (cancel_epi (P.map ((ModuleCech.LocalCohomology.quotientProjection f).app ℱ))).1
  calc
    _ = P.map ((ModuleCech.LocalCohomology.numeratorClass f).app ℱ) ≫ cechPullback := by
      rw [← Category.assoc, ← P.map_comp, ModuleCech.LocalCohomology.cechClass_π]
    _ = coefficientPullback ≫
        (ModuleCech.LocalCohomology.numeratorClass
          (fun i ↦ g.appTop.hom (f i))).app ((Scheme.Modules.pullback g).obj ℱ) :=
      numeratorClassSq.w
    _ = coefficientPullback ≫
        ((ModuleCech.LocalCohomology.quotientProjection
          (fun i ↦ g.appTop.hom (f i))).app ((Scheme.Modules.pullback g).obj ℱ) ≫
        (ModuleCech.LocalCohomology.cechClass
          (fun i ↦ g.appTop.hom (f i))).app ((Scheme.Modules.pullback g).obj ℱ)) := by
      rw [ModuleCech.LocalCohomology.cechClass_π]
    _ = _ := by rw [← Category.assoc, ← quotientProjectionSq.w, Category.assoc]

/-- Pullback preserves the quotient-descended top Čech numerator class
`s ↦ [s / ∏ i, f i]` for the pulled-back family of equations. -/
theorem cechClass_pullback_commSq {X X' : Scheme.{u}} (g : X' ⟶ X) {c : ℕ}
    (f : Fin c → Γ(X, ⊤)) (ℱ : X.Modules)
    (hE : ((ModuleCech.ofSectionsDerivedFunctor f).obj ℱ).IsLE (c : ℤ)) :
    CommSq
      ((RingedSpace.Hom.pullback g.toLRSHom.toShHom).map
        ((ModuleCech.LocalCohomology.cechClass f).app ℱ))
      (quotientPullback g f ℱ) (cechPullback g f ℱ hE)
      ((ModuleCech.LocalCohomology.cechClass
        (fun i ↦ g.appTop.hom (f i))).app ((Scheme.Modules.pullback g).obj ℱ)) := sorry

/-- Compatible quotient-projection and quotient-class squares yield the class-map square after
closed-subset pushforward. -/
theorem classMap_commSq_of_quotient {X X' : Scheme.{u}} (g : X' ⟶ X) {c : ℕ}
    (f : Fin c → Γ(X, ⊤)) (ℱ : X.Modules)
    (closedPullback :
      SheafOfModules.ClosedSubset.Modules X.toRingedSpace.ringCatSheaf
          (ModuleCech.ofSectionsZeroLocus f) ⥤
        SheafOfModules.ClosedSubset.Modules X'.toRingedSpace.ringCatSheaf
          (ModuleCech.ofSectionsZeroLocus (fun i ↦ g.appTop.hom (f i))))
    (coefficientPullback :
      closedPullback.obj ((ModuleCech.LocalCohomology.pullbackFunctor f).obj ℱ) ⟶
        (ModuleCech.LocalCohomology.pullbackFunctor
          (fun i ↦ g.appTop.hom (f i))).obj ((Scheme.Modules.pullback g).obj ℱ))
    (supportedBaseChange :
      closedPullback.obj ((ModuleCech.LocalCohomology.cohomologyFunctor f).obj ℱ) ⟶
        (ModuleCech.LocalCohomology.cohomologyFunctor
          (fun i ↦ g.appTop.hom (f i))).obj ((Scheme.Modules.pullback g).obj ℱ))
    (quotientPullback :
      closedPullback.obj ((ModuleCech.LocalCohomology.zeroLocusPullback f).obj ℱ) ⟶
        (ModuleCech.LocalCohomology.zeroLocusPullback
          (fun i ↦ g.appTop.hom (f i))).obj ((Scheme.Modules.pullback g).obj ℱ))
    (quotientProjectionSq :
      CommSq
        (closedPullback.map
          ((ModuleCech.LocalCohomology.pullbackQuotientProjection f).app ℱ))
        coefficientPullback quotientPullback
        ((ModuleCech.LocalCohomology.pullbackQuotientProjection
          (fun i ↦ g.appTop.hom (f i))).app ((Scheme.Modules.pullback g).obj ℱ)))
    (quotientClassSq :
      CommSq
        (closedPullback.map ((ModuleCech.LocalCohomology.quotientClassMap f).app ℱ))
        quotientPullback supportedBaseChange
        ((ModuleCech.LocalCohomology.quotientClassMap
          (fun i ↦ g.appTop.hom (f i))).app ((Scheme.Modules.pullback g).obj ℱ))) :
    let pushforward := SheafOfModules.ClosedSubset.pushforward
      X'.toRingedSpace.ringCatSheaf
        (ModuleCech.ofSectionsZeroLocus (fun i ↦ g.appTop.hom (f i)))
    CommSq
      (pushforward.map
        (closedPullback.map ((ModuleCech.LocalCohomology.classMap f).app ℱ)))
      (pushforward.map coefficientPullback) (pushforward.map supportedBaseChange)
      (pushforward.map ((ModuleCech.LocalCohomology.classMap
        (fun i ↦ g.appTop.hom (f i))).app ((Scheme.Modules.pullback g).obj ℱ))) := by
  simpa only [ModuleCech.LocalCohomology.classMap, NatTrans.comp_app, Functor.map_comp]
    using (quotientProjectionSq.horiz_comp quotientClassSq).map
      (SheafOfModules.ClosedSubset.pushforward X'.toRingedSpace.ringCatSheaf
        (ModuleCech.ofSectionsZeroLocus (fun i ↦ g.appTop.hom (f i))))

/-- For a quasicoherent module, the class maps commute directly in the module category on the
pulled-back zero locus. The horizontal maps are the concrete pullbacks associated to
`RingedSpace.ClosedSubset.restrictedHom`. -/
theorem restrictedClassMap_commSq {X X' : Scheme.{u}} (g : X' ⟶ X) {c : ℕ}
    (f : Fin c → Γ(X, ⊤)) (ℱ : X.Modules) [ℱ.IsQuasicoherent]
    (hZ : RingedSpace.ClosedSubset.preimage g.toLRSHom.toShHom
        (ModuleCech.ofSectionsZeroLocus f) =
      ModuleCech.ofSectionsZeroLocus (fun i ↦ g.appTop.hom (f i)))
    (squareIso :
      restrictedDerivedPullbackTo g f hZ ⋙
          Derived.pushforward X'.toRingedSpace.ringCatSheaf
            (ModuleCech.ofSectionsZeroLocus (fun i ↦ g.appTop.hom (f i))) ≅
        Derived.pushforward X.toRingedSpace.ringCatSheaf
            (ModuleCech.ofSectionsZeroLocus f) ⋙
          RingedSpace.modulePullbackDerived g.toLRSHom.toShHom)
    (hE : ((RingedSpace.ClosedSubset.moduleEquivalence X.toRingedSpace
      (ModuleCech.ofSectionsZeroLocus f)).mapDerivedCategory.inverse.obj
        (supportedObject f ℱ)).IsLE (c : ℤ))
    [IsIso (singlePullbackHomologyComparison
      (RingedSpace.ClosedSubset.restrictedHom g.toLRSHom.toShHom
        (ModuleCech.ofSectionsZeroLocus f))
      ((DerivedCategory.homologyFunctor
        (RingedSpace.ClosedSubset.ringedSpace X.toRingedSpace
          (ModuleCech.ofSectionsZeroLocus f)).Modules (c : ℤ)).obj
        ((RingedSpace.ClosedSubset.moduleEquivalence X.toRingedSpace
          (ModuleCech.ofSectionsZeroLocus f)).mapDerivedCategory.inverse.obj
            (supportedObject f ℱ))) (c : ℤ))]
    [IsIso ((DerivedCategory.homologyFunctor
      (RingedSpace.ClosedSubset.ringedSpace X'.toRingedSpace
        (RingedSpace.ClosedSubset.preimage g.toLRSHom.toShHom
          (ModuleCech.ofSectionsZeroLocus f))).Modules (c : ℤ)).map
      ((RingedSpace.modulePullbackDerived
        (RingedSpace.ClosedSubset.restrictedHom g.toLRSHom.toShHom
          (ModuleCech.ofSectionsZeroLocus f))).map
        (upperCohomologyProjection
          ((RingedSpace.ClosedSubset.moduleEquivalence X.toRingedSpace
            (ModuleCech.ofSectionsZeroLocus f)).mapDerivedCategory.inverse.obj
              (supportedObject f ℱ)) (c : ℤ) hE)))] :
    CommSq
      ((restrictedPullbackTo g f hZ).map
        ((ModuleCech.LocalCohomology.classMap f).app ℱ))
      (restrictedCoefficientComparisonTo g f ℱ hZ (restrictedSquare g f))
      (restrictedSupportedBaseChange g f ℱ hZ squareIso
        (restrictedLocalCohomology_isLE f ℱ))
      ((ModuleCech.LocalCohomology.classMap
        (fun i ↦ g.appTop.hom (f i))).app ((Scheme.Modules.pullback g).obj ℱ)) := sorry

/-- The source-form class-map square, using the canonical equality between the inverse-image
closed subset and the zero locus of the pulled-back equations. -/
theorem classMap_restricted_commSq {X X' : Scheme.{u}} (g : X' ⟶ X) {c : ℕ}
    (f : Fin c → Γ(X, ⊤)) (ℱ : X.Modules) [ℱ.IsQuasicoherent] :
    CommSq
      ((restrictedPullbackTo g f (zeroLocus_preimage g f)).map
        ((ModuleCech.LocalCohomology.classMap f).app ℱ))
      (restrictedCoefficientComparisonTo g f ℱ (zeroLocus_preimage g f)
        (restrictedSquare g f))
      (restrictedSupportedBaseChange g f ℱ (zeroLocus_preimage g f)
        (restrictedDerivedPushforwardIso g f) (restrictedLocalCohomology_isLE f ℱ))
      ((ModuleCech.LocalCohomology.classMap
        (fun i ↦ g.appTop.hom (f i))).app ((Scheme.Modules.pullback g).obj ℱ)) := by
  exact restrictedClassMap_commSq g f ℱ (zeroLocus_preimage g f)
    (restrictedDerivedPushforwardIso g f) (restrictedLocalCohomology_isLE f ℱ)

/-- The ambient pushed-forward class-map square obtained from the canonical direct restricted
square on the two zero loci. -/
theorem classMap_restricted_pushforward_commSq {X X' : Scheme.{u}}
    (g : X' ⟶ X) {c : ℕ} (f : Fin c → Γ(X, ⊤)) (ℱ : X.Modules)
    [ℱ.IsQuasicoherent] :
    let pushforward := SheafOfModules.ClosedSubset.pushforward
      X'.toRingedSpace.ringCatSheaf
        (ModuleCech.ofSectionsZeroLocus (fun i ↦ g.appTop.hom (f i)))
    CommSq
      (pushforward.map ((restrictedPullbackTo g f (zeroLocus_preimage g f)).map
        ((ModuleCech.LocalCohomology.classMap f).app ℱ)))
      (pushforward.map (restrictedCoefficientComparisonTo g f ℱ
        (zeroLocus_preimage g f) (restrictedSquare g f)))
      (pushforward.map (restrictedSupportedBaseChange g f ℱ
        (zeroLocus_preimage g f) (restrictedDerivedPushforwardIso g f)
          (restrictedLocalCohomology_isLE f ℱ)))
      (pushforward.map ((ModuleCech.LocalCohomology.classMap
        (fun i ↦ g.appTop.hom (f i))).app ((Scheme.Modules.pullback g).obj ℱ))) := by
  exact (classMap_restricted_commSq g f ℱ).map
    (SheafOfModules.ClosedSubset.pushforward X'.toRingedSpace.ringCatSheaf
      (ModuleCech.ofSectionsZeroLocus (fun i ↦ g.appTop.hom (f i))))

/-- For the canonical restricted pullback maps, the direct class-map square commutes exactly
when its image under faithful closed-subset pushforward commutes. -/
theorem classMap_restricted_pushforward_bridge {X X' : Scheme.{u}}
    (g : X' ⟶ X) {c : ℕ} (f : Fin c → Γ(X, ⊤)) (ℱ : X.Modules)
    [ℱ.IsQuasicoherent] :
    CommSq
        ((restrictedPullbackTo g f (zeroLocus_preimage g f)).map
          ((ModuleCech.LocalCohomology.classMap f).app ℱ))
        (restrictedCoefficientComparisonTo g f ℱ (zeroLocus_preimage g f)
          (restrictedSquare g f))
        (restrictedSupportedBaseChange g f ℱ (zeroLocus_preimage g f)
          (restrictedDerivedPushforwardIso g f) (restrictedLocalCohomology_isLE f ℱ))
        ((ModuleCech.LocalCohomology.classMap
          (fun i ↦ g.appTop.hom (f i))).app ((Scheme.Modules.pullback g).obj ℱ)) ↔
      let pushforward := SheafOfModules.ClosedSubset.pushforward
        X'.toRingedSpace.ringCatSheaf
          (ModuleCech.ofSectionsZeroLocus (fun i ↦ g.appTop.hom (f i)))
      CommSq
        (pushforward.map ((restrictedPullbackTo g f (zeroLocus_preimage g f)).map
          ((ModuleCech.LocalCohomology.classMap f).app ℱ)))
        (pushforward.map (restrictedCoefficientComparisonTo g f ℱ
          (zeroLocus_preimage g f) (restrictedSquare g f)))
        (pushforward.map (restrictedSupportedBaseChange g f ℱ
          (zeroLocus_preimage g f) (restrictedDerivedPushforwardIso g f)
            (restrictedLocalCohomology_isLE f ℱ)))
        (pushforward.map ((ModuleCech.LocalCohomology.classMap
          (fun i ↦ g.appTop.hom (f i))).app ((Scheme.Modules.pullback g).obj ℱ))) := by
  let P := SheafOfModules.ClosedSubset.pushforward X'.toRingedSpace.ringCatSheaf
    (ModuleCech.ofSectionsZeroLocus (fun i ↦ g.appTop.hom (f i)))
  letI : P.Faithful :=
    (SheafOfModules.ClosedSubset.SectionsWithSupport.pushforwardFullyFaithful
      X'.toRingedSpace.ringCatSheaf
      (ModuleCech.ofSectionsZeroLocus (fun i ↦ g.appTop.hom (f i)))).faithful
  constructor
  · intro sq
    exact sq.map P
  · intro sq
    constructor
    apply P.map_injective
    simpa only [Functor.map_comp] using sq.w

/-- Faithful direct image carries the direct restricted class-map square to its ambient
pushed-forward square. -/
theorem restrictedClassMap_pushforward_commSq {X X' : Scheme.{u}}
    (g : X' ⟶ X) {c : ℕ} (f : Fin c → Γ(X, ⊤)) (ℱ : X.Modules)
    [ℱ.IsQuasicoherent]
    (hZ : RingedSpace.ClosedSubset.preimage g.toLRSHom.toShHom
        (ModuleCech.ofSectionsZeroLocus f) =
      ModuleCech.ofSectionsZeroLocus (fun i ↦ g.appTop.hom (f i)))
    (squareIso :
      restrictedDerivedPullbackTo g f hZ ⋙
          Derived.pushforward X'.toRingedSpace.ringCatSheaf
            (ModuleCech.ofSectionsZeroLocus (fun i ↦ g.appTop.hom (f i))) ≅
        Derived.pushforward X.toRingedSpace.ringCatSheaf
            (ModuleCech.ofSectionsZeroLocus f) ⋙
          RingedSpace.modulePullbackDerived g.toLRSHom.toShHom)
    (hE : ((RingedSpace.ClosedSubset.moduleEquivalence X.toRingedSpace
      (ModuleCech.ofSectionsZeroLocus f)).mapDerivedCategory.inverse.obj
        (supportedObject f ℱ)).IsLE (c : ℤ))
    [IsIso (singlePullbackHomologyComparison
      (RingedSpace.ClosedSubset.restrictedHom g.toLRSHom.toShHom
        (ModuleCech.ofSectionsZeroLocus f))
      ((DerivedCategory.homologyFunctor
        (RingedSpace.ClosedSubset.ringedSpace X.toRingedSpace
          (ModuleCech.ofSectionsZeroLocus f)).Modules (c : ℤ)).obj
        ((RingedSpace.ClosedSubset.moduleEquivalence X.toRingedSpace
          (ModuleCech.ofSectionsZeroLocus f)).mapDerivedCategory.inverse.obj
            (supportedObject f ℱ))) (c : ℤ))]
    [IsIso ((DerivedCategory.homologyFunctor
      (RingedSpace.ClosedSubset.ringedSpace X'.toRingedSpace
        (RingedSpace.ClosedSubset.preimage g.toLRSHom.toShHom
          (ModuleCech.ofSectionsZeroLocus f))).Modules (c : ℤ)).map
      ((RingedSpace.modulePullbackDerived
        (RingedSpace.ClosedSubset.restrictedHom g.toLRSHom.toShHom
          (ModuleCech.ofSectionsZeroLocus f))).map
        (upperCohomologyProjection
          ((RingedSpace.ClosedSubset.moduleEquivalence X.toRingedSpace
            (ModuleCech.ofSectionsZeroLocus f)).mapDerivedCategory.inverse.obj
              (supportedObject f ℱ)) (c : ℤ) hE)))] :
    let pushforward := SheafOfModules.ClosedSubset.pushforward
      X'.toRingedSpace.ringCatSheaf
        (ModuleCech.ofSectionsZeroLocus (fun i ↦ g.appTop.hom (f i)))
    CommSq
      (pushforward.map ((restrictedPullbackTo g f hZ).map
        ((ModuleCech.LocalCohomology.classMap f).app ℱ)))
      (pushforward.map
        (restrictedCoefficientComparisonTo g f ℱ hZ (restrictedSquare g f)))
      (pushforward.map (restrictedSupportedBaseChange g f ℱ hZ squareIso hE))
      (pushforward.map ((ModuleCech.LocalCohomology.classMap
        (fun i ↦ g.appTop.hom (f i))).app ((Scheme.Modules.pullback g).obj ℱ))) := by
  exact (restrictedClassMap_commSq g f ℱ hZ squareIso hE).map
    (SheafOfModules.ClosedSubset.pushforward X'.toRingedSpace.ringCatSheaf
      (ModuleCech.ofSectionsZeroLocus (fun i ↦ g.appTop.hom (f i))))

/-- The direct restricted class-map square commutes if and only if its image under faithful
closed-subset pushforward commutes; both sides use the same canonical restricted maps. -/
theorem restrictedClassMap_pushforward_bridge {X X' : Scheme.{u}}
    (g : X' ⟶ X) {c : ℕ} (f : Fin c → Γ(X, ⊤)) (ℱ : X.Modules)
    [ℱ.IsQuasicoherent]
    (hZ : RingedSpace.ClosedSubset.preimage g.toLRSHom.toShHom
        (ModuleCech.ofSectionsZeroLocus f) =
      ModuleCech.ofSectionsZeroLocus (fun i ↦ g.appTop.hom (f i)))
    (squareIso :
      restrictedDerivedPullbackTo g f hZ ⋙
          Derived.pushforward X'.toRingedSpace.ringCatSheaf
            (ModuleCech.ofSectionsZeroLocus (fun i ↦ g.appTop.hom (f i))) ≅
        Derived.pushforward X.toRingedSpace.ringCatSheaf
            (ModuleCech.ofSectionsZeroLocus f) ⋙
          RingedSpace.modulePullbackDerived g.toLRSHom.toShHom)
    (hE : ((RingedSpace.ClosedSubset.moduleEquivalence X.toRingedSpace
      (ModuleCech.ofSectionsZeroLocus f)).mapDerivedCategory.inverse.obj
        (supportedObject f ℱ)).IsLE (c : ℤ))
    [IsIso (singlePullbackHomologyComparison
      (RingedSpace.ClosedSubset.restrictedHom g.toLRSHom.toShHom
        (ModuleCech.ofSectionsZeroLocus f))
      ((DerivedCategory.homologyFunctor
        (RingedSpace.ClosedSubset.ringedSpace X.toRingedSpace
          (ModuleCech.ofSectionsZeroLocus f)).Modules (c : ℤ)).obj
        ((RingedSpace.ClosedSubset.moduleEquivalence X.toRingedSpace
          (ModuleCech.ofSectionsZeroLocus f)).mapDerivedCategory.inverse.obj
            (supportedObject f ℱ))) (c : ℤ))]
    [IsIso ((DerivedCategory.homologyFunctor
      (RingedSpace.ClosedSubset.ringedSpace X'.toRingedSpace
        (RingedSpace.ClosedSubset.preimage g.toLRSHom.toShHom
          (ModuleCech.ofSectionsZeroLocus f))).Modules (c : ℤ)).map
      ((RingedSpace.modulePullbackDerived
        (RingedSpace.ClosedSubset.restrictedHom g.toLRSHom.toShHom
          (ModuleCech.ofSectionsZeroLocus f))).map
        (upperCohomologyProjection
          ((RingedSpace.ClosedSubset.moduleEquivalence X.toRingedSpace
            (ModuleCech.ofSectionsZeroLocus f)).mapDerivedCategory.inverse.obj
              (supportedObject f ℱ)) (c : ℤ) hE)))] :
    CommSq
        ((restrictedPullbackTo g f hZ).map
          ((ModuleCech.LocalCohomology.classMap f).app ℱ))
        (restrictedCoefficientComparisonTo g f ℱ hZ (restrictedSquare g f))
        (restrictedSupportedBaseChange g f ℱ hZ squareIso hE)
        ((ModuleCech.LocalCohomology.classMap
          (fun i ↦ g.appTop.hom (f i))).app ((Scheme.Modules.pullback g).obj ℱ)) ↔
      let pushforward := SheafOfModules.ClosedSubset.pushforward
        X'.toRingedSpace.ringCatSheaf
          (ModuleCech.ofSectionsZeroLocus (fun i ↦ g.appTop.hom (f i)))
      CommSq
        (pushforward.map ((restrictedPullbackTo g f hZ).map
          ((ModuleCech.LocalCohomology.classMap f).app ℱ)))
        (pushforward.map
          (restrictedCoefficientComparisonTo g f ℱ hZ (restrictedSquare g f)))
        (pushforward.map (restrictedSupportedBaseChange g f ℱ hZ squareIso hE))
        (pushforward.map ((ModuleCech.LocalCohomology.classMap
          (fun i ↦ g.appTop.hom (f i))).app ((Scheme.Modules.pullback g).obj ℱ))) := by
  let P := SheafOfModules.ClosedSubset.pushforward X'.toRingedSpace.ringCatSheaf
    (ModuleCech.ofSectionsZeroLocus (fun i ↦ g.appTop.hom (f i)))
  letI : P.Faithful :=
    (SheafOfModules.ClosedSubset.SectionsWithSupport.pushforwardFullyFaithful
      X'.toRingedSpace.ringCatSheaf
      (ModuleCech.ofSectionsZeroLocus (fun i ↦ g.appTop.hom (f i)))).faithful
  constructor
  · intro sq
    exact sq.map P
  · intro sq
    constructor
    apply P.map_injective
    simpa only [Functor.map_comp] using sq.w

/-- For a quasicoherent module, the two canonical class maps commute with the degree-`c`
supported base-change map after direct image to the ambient ringed space. -/
theorem classMap_pushforward_commSq {X X' : Scheme.{u}} (g : X' ⟶ X) {c : ℕ}
    (f : Fin c → Γ(X, ⊤)) (ℱ : X.Modules) [ℱ.IsQuasicoherent]
    {closedPullback :
      ModuleDerived X.toRingedSpace.ringCatSheaf (ModuleCech.ofSectionsZeroLocus f) ⥤
        ModuleDerived X'.toRingedSpace.ringCatSheaf
          (ModuleCech.ofSectionsZeroLocus (fun i ↦ g.appTop.hom (f i)))}
    (squareIso :
      closedPullback ⋙ Derived.pushforward X'.toRingedSpace.ringCatSheaf
          (ModuleCech.ofSectionsZeroLocus (fun i ↦ g.appTop.hom (f i))) ≅
        Derived.pushforward X.toRingedSpace.ringCatSheaf
            (ModuleCech.ofSectionsZeroLocus f) ⋙
          RingedSpace.modulePullbackDerived g.toLRSHom.toShHom)
    (hE : (pushedSupportedObject f ℱ).IsLE (c : ℤ)) :
    let sourcePushforward := SheafOfModules.ClosedSubset.pushforward
      X.toRingedSpace.ringCatSheaf (ModuleCech.ofSectionsZeroLocus f)
    let targetPushforward := SheafOfModules.ClosedSubset.pushforward
      X'.toRingedSpace.ringCatSheaf
        (ModuleCech.ofSectionsZeroLocus (fun i ↦ g.appTop.hom (f i)))
    CommSq
      ((RingedSpace.Hom.pullback g.toLRSHom.toShHom).map
        ((SheafOfModules.pullbackPushforwardAdjunction
          (SheafOfModules.ClosedSubset.structureMap X.toRingedSpace.ringCatSheaf
            (ModuleCech.ofSectionsZeroLocus f))).unit.app
              ((Scheme.Modules.toRingedSpace X).obj ℱ) ≫
          sourcePushforward.map ((ModuleCech.LocalCohomology.classMap f).app ℱ)))
      (coefficientPullback g ℱ) (supportedBaseChange g f ℱ squareIso hE)
      ((SheafOfModules.pullbackPushforwardAdjunction
        (SheafOfModules.ClosedSubset.structureMap X'.toRingedSpace.ringCatSheaf
          (ModuleCech.ofSectionsZeroLocus (fun i ↦ g.appTop.hom (f i))))).unit.app
            ((Scheme.Modules.toRingedSpace X').obj ((Scheme.Modules.pullback g).obj ℱ)) ≫
        targetPushforward.map ((ModuleCech.LocalCohomology.classMap
          (fun i ↦ g.appTop.hom (f i))).app ((Scheme.Modules.pullback g).obj ℱ))) := by
  have sq := ((quotientProjectionCommSq g f ℱ).horiz_comp
    (cechClass_pullback_commSq g f ℱ (ofSectionsDerived_isLE f ℱ))).horiz_comp
      (comparison_pullback_commSq g f ℱ squareIso (ofSectionsDerived_isLE f ℱ) hE)
  dsimp only
  erw [ModuleCech.LocalCohomology.classMap_pushforward f ℱ,
    ModuleCech.LocalCohomology.classMap_pushforward
      (fun i ↦ g.appTop.hom (f i)) ((Scheme.Modules.pullback g).obj ℱ)]
  erw [Functor.map_comp, Functor.map_comp]
  set_option backward.isDefEq.respectTransparency false in
    simpa only [Functor.id_obj, Functor.comp_obj, Category.assoc] using sq

/-- Faithfulness of closed-subset pushforward identifies a direct class-map square with its
ambient pushed-forward square. -/
theorem classMap_pushforward_bridge {X X' : Scheme.{u}} (g : X' ⟶ X) {c : ℕ}
    (f : Fin c → Γ(X, ⊤)) (ℱ : X.Modules)
    (closedPullback :
      SheafOfModules.ClosedSubset.Modules X.toRingedSpace.ringCatSheaf
          (ModuleCech.ofSectionsZeroLocus f) ⥤
        SheafOfModules.ClosedSubset.Modules X'.toRingedSpace.ringCatSheaf
          (ModuleCech.ofSectionsZeroLocus (fun i ↦ g.appTop.hom (f i))))
    (coefficientPullback :
      closedPullback.obj ((ModuleCech.LocalCohomology.pullbackFunctor f).obj ℱ) ⟶
        (ModuleCech.LocalCohomology.pullbackFunctor
          (fun i ↦ g.appTop.hom (f i))).obj ((Scheme.Modules.pullback g).obj ℱ))
    (supportedBaseChange :
      closedPullback.obj ((ModuleCech.LocalCohomology.cohomologyFunctor f).obj ℱ) ⟶
        (ModuleCech.LocalCohomology.cohomologyFunctor
          (fun i ↦ g.appTop.hom (f i))).obj ((Scheme.Modules.pullback g).obj ℱ)) :
    CommSq (closedPullback.map ((ModuleCech.LocalCohomology.classMap f).app ℱ))
        coefficientPullback supportedBaseChange
        ((ModuleCech.LocalCohomology.classMap
          (fun i ↦ g.appTop.hom (f i))).app ((Scheme.Modules.pullback g).obj ℱ)) ↔
      let pushforward := SheafOfModules.ClosedSubset.pushforward
        X'.toRingedSpace.ringCatSheaf
          (ModuleCech.ofSectionsZeroLocus (fun i ↦ g.appTop.hom (f i)))
      CommSq
        (pushforward.map
          (closedPullback.map ((ModuleCech.LocalCohomology.classMap f).app ℱ)))
        (pushforward.map coefficientPullback) (pushforward.map supportedBaseChange)
        (pushforward.map ((ModuleCech.LocalCohomology.classMap
          (fun i ↦ g.appTop.hom (f i))).app ((Scheme.Modules.pullback g).obj ℱ))) := by
  let P := SheafOfModules.ClosedSubset.pushforward X'.toRingedSpace.ringCatSheaf
    (ModuleCech.ofSectionsZeroLocus (fun i ↦ g.appTop.hom (f i)))
  letI : P.Faithful :=
    (SheafOfModules.ClosedSubset.SectionsWithSupport.pushforwardFullyFaithful
      X'.toRingedSpace.ringCatSheaf
      (ModuleCech.ofSectionsZeroLocus (fun i ↦ g.appTop.hom (f i)))).faithful
  constructor
  · intro sq
    exact sq.map P
  · intro sq
    constructor
    apply P.map_injective
    simpa only [Functor.map_comp] using sq.w

end ModuleCech.BaseChange
