module

public import ReasLib.AlgebraicGeometry.Scheme.ProEtale.Derived.Basic
public import ReasLib.Algebra.Category.ModuleCat.Sheaf.CoefficientLift
public import ReasLib.Algebra.Category.ModuleCat.Sheaf.Restriction
public import ReasLib.AlgebraicGeometry.Scheme.Sites.Etale.Constructible.ProEtaleComparison
public import ReasLib.CategoryTheory.DerivedCategory.CohomologyIn.Basic
public import ReasLib.AlgebraicGeometry.RingedSite.Module.Derived.TorDimension.Local
public import Mathlib.CategoryTheory.ObjectProperty.FullSubcategory
public import Mathlib.RingTheory.Noetherian.Defs

@[expose] public section

open CategoryTheory
open CategoryTheory.Limits
open CategoryTheory.MonoidalCategory
open CategoryTheory.DerivedCategory
open CategoryTheory.Sheaf
open AlgebraicGeometry
open AlgebraicGeometry.Scheme
open RingedSite.Hom
open scoped ZeroObject

noncomputable section

universe u v z

namespace AlgebraicGeometry.Scheme.ProetaleDerived

section SeparateUniverses

variable {X : Scheme.{u}} {Λ : Type v} [CommRing Λ] [IsNoetherianRing Λ]
variable [HasSheafify (ProEt.topology X) (ModuleCat.{max v z} Λ)]
variable [HasDerivedCategory (Sheaf (ProEt.topology X) (ModuleCat.{max v z} Λ))]

-- Local declaration justification (instance diamond): `Sheaf` is a `FullSubcategory`,
-- so `HasZeroMorphisms`/`Preadditive` are synthesized from that embedding, while
-- derived tensor and `mapDerivedCategory` are typed using `Abelian.toPreadditive`.
attribute [-instance] ObjectProperty.instHasZeroMorphismsFullSubcategory
attribute [-instance] Preadditive.fullSubcategory

variable [HasWeakSheafify (ProEt.topology X) CommRingCat.{v}]
variable [HasWeakSheafify (ProEt.topology X) RingCat.{v}]
variable [HasWeakSheafify (ProEt.topology X) AddCommGrpCat.{max v z}]
variable [(ProEt.topology X).WEqualsLocallyBijective RingCat.{v}]
variable [(ProEt.topology X).WEqualsLocallyBijective AddCommGrpCat.{max v z}]
variable [(ProEt.topology X).HasSheafCompose (forget₂ CommRingCat.{v} RingCat.{v})]
variable [(ProEt.topology X).HasSheafCompose (forget₂ RingCat.{v} AddCommGrpCat.{v})]
variable [(ProEt.topology X).PreservesSheafification (forget₂ CommRingCat.{v} RingCat.{v})]
variable [UnivLE.{u + 1, max v z}]
variable [LocallySmall
  (SheafOfModules (ringSheafOfComm (constantCoefficientRing X Λ)))]
variable [WellPowered
  (SheafOfModules (ringSheafOfComm (constantCoefficientRing X Λ)))]

variable [∀ U : X.ProEt, HasWeakSheafify ((ProEt.topology X).over U) AddCommGrpCat.{max v z}]
variable [∀ U : X.ProEt,
  ((ProEt.topology X).over U).WEqualsLocallyBijective AddCommGrpCat.{max v z}]
variable [∀ U : X.ProEt, HasWeakSheafify ((ProEt.topology X).over U) (ModuleCat.{max v z} Λ)]
variable [∀ {Y : Scheme.{u}} (f : Y ⟶ X) (P : X.ProEtᵒᵖ ⥤ ModuleCat.{max v z} Λ),
  (ProEt.baseChange f).op.HasLeftKanExtension P]
variable [∀ {Y : Scheme.{u}}, HasWeakSheafify (ProEt.topology Y) (ModuleCat.{max v z} Λ)]
variable [∀ {Y : Scheme.{u}} (U : Y.ProEt),
  HasWeakSheafify ((ProEt.topology Y).over U) (ModuleCat.{max v z} Λ)]

/-- Lift only the coefficient rings to the module universe.  The equivalence keeps every
module carrier and restriction function; tensor products can then use the canonical owner. -/
def coefficientLiftEquivalence :
    RingedSite.ModuleCat.{max v z}
        (RingedSite.ofCommRingSheaf (ProEt.topology X) (constantCoefficientRing X Λ)) ≌
      RingedSite.ModuleCat.{max v z}
        (RingedSite.ofCommRingSheaf (ProEt.topology X)
          (SheafOfModules.CoefficientLift.commRing.{u + 1, u, v, z}
            (constantCoefficientRing X Λ))) :=
  (SheafOfModules.CoefficientLift.equivalence.{u + 1, u, v, z}
    (ringSheafOfComm (constantCoefficientRing X Λ))).trans
      (SheafOfModules.Restriction.equivalenceOfIso
        (SheafOfModules.CoefficientLift.commRingForgetIso.{u + 1, u, v, z}
          (constantCoefficientRing X Λ)).symm)

/-- Coefficient lifting is additive because it preserves the component functions. -/
instance coefficientLiftEquivalence_additive :
    (coefficientLiftEquivalence (X := X) (Λ := Λ)).functor.Additive where
  map_add := by intros; ext U m; rfl

/-- The derived coefficient lift is induced by the actual exact coefficient equivalence. -/
def toLiftedConstantModuleDerived (K : ProetaleDerived X Λ) :
    ModuleDerived.{max v z}
      (RingedSite.ofCommRingSheaf (ProEt.topology X)
        (SheafOfModules.CoefficientLift.commRing.{u + 1, u, v, z}
          (constantCoefficientRing X Λ))) := by
  let e := coefficientLiftEquivalence (X := X) (Λ := Λ)
  letI := RingedSite.Hom.moduleCat_hasDerivedCategory
    (RingedSite.ofCommRingSheaf (ProEt.topology X) (constantCoefficientRing X Λ))
  letI := RingedSite.Hom.moduleCat_hasDerivedCategory
    (RingedSite.ofCommRingSheaf (ProEt.topology X)
      (SheafOfModules.CoefficientLift.commRing.{u + 1, u, v, z}
        (constantCoefficientRing X Λ)))
  exact e.functor.mapDerivedCategory.obj (toConstantModuleDerived K)

/-- The covering-local finite Tor-dimension condition after transport of an object of
`D(X_proétale, Λ)` to the constant-`Λ` ringed site. -/
def locallyHasFiniteTorDimension (K : ProetaleDerived X Λ) : Prop :=
  ModuleDerived.LocallyHasFiniteTorDimension
    (O := SheafOfModules.CoefficientLift.commRing.{u + 1, u, v, z}
      (constantCoefficientRing X Λ)) (toLiftedConstantModuleDerived K)

/-- Local finite Tor dimension on `D(X_proétale, Λ)` is the covering-local predicate on the
constant-coefficient image. -/
theorem locallyHasFiniteTorDimension_lifted_iff (K : ProetaleDerived X Λ) :
    locallyHasFiniteTorDimension K ↔
      ModuleDerived.LocallyHasFiniteTorDimension
    (O := SheafOfModules.CoefficientLift.commRing.{u + 1, u, v, z}
      (constantCoefficientRing X Λ)) (toLiftedConstantModuleDerived K) := Iff.rfl

variable (I : Ideal Λ)
variable [HasSheafify (ProEt.topology X) (ModuleCat.{max v z} (Λ ⧸ I ^ (1 : ℕ)))]
variable [HasDerivedCategory (Sheaf (ProEt.topology X) (ModuleCat.{max v z} (Λ ⧸ I ^ (1 : ℕ))))]
variable [(proEtModuleExtendScalars (Ideal.Quotient.mk (I ^ (1 : ℕ))) X).Additive]
variable [(Functor.Homotopy.toDerived
    (proEtModuleExtendScalars (Ideal.Quotient.mk (I ^ (1 : ℕ))) X)).HasLeftDerivedFunctor
  (HomotopyCategory.quasiIso (Sheaf (ProEt.topology X) (ModuleCat.{max v z} Λ)) (ComplexShape.up ℤ))]
variable [LocallySmall
  (SheafOfModules (ringSheafOfComm (constantCoefficientRing X (Λ ⧸ I ^ (1 : ℕ)))))]
variable [WellPowered
  (SheafOfModules (ringSheafOfComm (constantCoefficientRing X (Λ ⧸ I ^ (1 : ℕ)))))]

variable [∀ U : X.ProEt, HasWeakSheafify ((ProEt.topology X).over U) (ModuleCat.{max v z} (Λ ⧸ I ^ (1 : ℕ)))]
variable [∀ {Y : Scheme.{u}} (f : Y ⟶ X) (P : X.ProEtᵒᵖ ⥤ ModuleCat.{max v z} (Λ ⧸ I ^ (1 : ℕ))),
  (ProEt.baseChange f).op.HasLeftKanExtension P]
variable [∀ {Y : Scheme.{u}}, HasWeakSheafify (ProEt.topology Y) (ModuleCat.{max v z} (Λ ⧸ I ^ (1 : ℕ)))]
variable [∀ {Y : Scheme.{u}} (U : Y.ProEt),
  HasWeakSheafify ((ProEt.topology Y).over U) (ModuleCat.{max v z} (Λ ⧸ I ^ (1 : ℕ)))]


/-- An object of `D(X_proétale, Λ)` is constructible with respect to `I` when it is derived
complete with respect to `I` and the reduction `K ⊗ᴸ underline{Λ / I}` has constructible
cohomology sheaves and locally has finite Tor dimension.
The site-size bound is on the module universe `max v z`, so small rings such as
`ℤ_ℓ : Type 0` do not require `UnivLE.{1, 0}` over `Scheme.{0}`. -/
class IsConstructible (K : ProetaleDerived X Λ) : Prop where
  /-- `K` is derived complete with respect to `I`. -/
  derivedComplete : IsDerivedCompleteWithRespectTo K I
  /-- The reduction has constructible cohomology sheaves. -/
  reduction_cohomologyIn :
    DerivedCategory.cohomologyIn
      (constructibleProEtaleModule X (Λ ⧸ I ^ (1 : ℕ))) (proEtReduction I 1 K)
  /-- The quotient-coefficient reduction locally has finite Tor dimension over Λ / I. -/
  reduction_locallyHasFiniteTorDimension :
    locallyHasFiniteTorDimension (proEtReduction I 1 K)

/-- Constructibility is equivalent to derived completeness, constructible cohomology of the
reduction, and local finite Tor dimension of the transported reduction. -/
theorem isConstructible_iff (K : ProetaleDerived X Λ) :
    IsConstructible I K ↔
      IsDerivedCompleteWithRespectTo K I ∧
        DerivedCategory.cohomologyIn
      (constructibleProEtaleModule X (Λ ⧸ I ^ (1 : ℕ))) (proEtReduction I 1 K) ∧
          locallyHasFiniteTorDimension (proEtReduction I 1 K) := sorry

/-- The three defining conditions of constructibility. -/
theorem IsConstructible.spec (K : ProetaleDerived X Λ) [IsConstructible I K] :
    IsDerivedCompleteWithRespectTo K I ∧
      DerivedCategory.cohomologyIn
      (constructibleProEtaleModule X (Λ ⧸ I ^ (1 : ℕ))) (proEtReduction I 1 K) ∧
        locallyHasFiniteTorDimension (proEtReduction I 1 K) := sorry

/-- The zero object of `D(X_proétale, Λ)` is constructible. -/
instance instIsConstructible_zero :
    IsConstructible I (0 : ProetaleDerived X Λ) := sorry

/-- The object property on `D(X_proétale, Λ)` selecting complexes constructible with respect to
`I`. -/
def constructibleObjectProperty :
    ObjectProperty (ProetaleDerived X Λ) :=
  fun K ↦ IsConstructible I K

/-- Membership in `constructibleObjectProperty` is the constructibility predicate. -/
theorem constructibleObjectProperty_apply (K : ProetaleDerived X Λ) :
    constructibleObjectProperty I K ↔ IsConstructible I K := sorry

variable (X)

/-- The full subcategory `D_cons(X, Λ)` of constructible objects in `D(X_proétale, Λ)`. -/
abbrev ProetaleConstructible :=
  (constructibleObjectProperty I : ObjectProperty (ProetaleDerived X Λ)).FullSubcategory

/-- An object of `D_cons(X, Λ)` is a constructible object of `D(X_proétale, Λ)`. -/
def ProetaleConstructible.mk (K : ProetaleDerived X Λ)
    (h : IsConstructible I K) :
    ProetaleConstructible X I :=
  ⟨K, h⟩

/-- An object of `D_cons(X, Λ)` is a constructible object of `D(X_proétale, Λ)`. -/
theorem ProetaleConstructible.mem_iff (K : ProetaleConstructible X I) :
    IsConstructible I K.obj := sorry

end SeparateUniverses

section SameUniverseComparison

variable {X : Scheme.{u}} {Λ : Type v} [CommRing Λ] [IsNoetherianRing Λ]
variable [HasSheafify (ProEt.topology X) (ModuleCat.{v} Λ)]
variable [HasDerivedCategory (Sheaf (ProEt.topology X) (ModuleCat.{v} Λ))]

-- Local declaration justification (instance diamond): `Sheaf` is a `FullSubcategory`,
-- so `HasZeroMorphisms`/`Preadditive` are synthesized from that embedding, while
-- derived tensor and `mapDerivedCategory` are typed using `Abelian.toPreadditive`.

variable [HasWeakSheafify (ProEt.topology X) CommRingCat.{v}]
variable [HasWeakSheafify (ProEt.topology X) RingCat.{v}]
variable [HasWeakSheafify (ProEt.topology X) AddCommGrpCat.{v}]
variable [(ProEt.topology X).WEqualsLocallyBijective RingCat.{v}]
variable [(ProEt.topology X).WEqualsLocallyBijective AddCommGrpCat.{v}]
variable [(ProEt.topology X).HasSheafCompose (forget₂ CommRingCat.{v} RingCat.{v})]
variable [(ProEt.topology X).HasSheafCompose (forget₂ RingCat.{v} AddCommGrpCat.{v})]
variable [(ProEt.topology X).PreservesSheafification (forget₂ CommRingCat.{v} RingCat.{v})]
variable [UnivLE.{u + 1, v}]
variable [LocallySmall
  (SheafOfModules (ringSheafOfComm (constantCoefficientRing X Λ)))]
variable [WellPowered
  (SheafOfModules (ringSheafOfComm (constantCoefficientRing X Λ)))]

/-- Localized module categories over the constant ring sheaf of `Λ` carry the standard
derived-category structure. -/
@[reducible] noncomputable def hasDerivedCategory_constantCoefficient_localization
    (U : (RingedSite.ofCommRingSheaf (ProEt.topology X)
        (constantCoefficientRing X Λ)).carrier) :
    HasDerivedCategory
      (RingedSite.ModuleCat.{v}
        ((RingedSite.ofCommRingSheaf (ProEt.topology X)
          (constantCoefficientRing X Λ)).localization U)) :=
  RingedSite.Hom.localizedModuleCatHasDerivedCategory
    (X := RingedSite.ofCommRingSheaf (ProEt.topology X) (constantCoefficientRing X Λ)) U

-- Slice Tor-dimension uses the structure-ring tensor on the constant coefficient sheaf.
variable [∀ U : X.ProEt,
  ((ProEt.topology X).over U).HasSheafCompose (forget₂ CommRingCat.{v} RingCat.{v})]
variable [∀ U : X.ProEt, HasWeakSheafify ((ProEt.topology X).over U) AddCommGrpCat.{v}]
variable [∀ U : X.ProEt,
  ((ProEt.topology X).over U).WEqualsLocallyBijective AddCommGrpCat.{v}]
variable [∀ U : X.ProEt, @DerivedTensor.Right.Has
    (SheafOfModules.RingedSite.ringedSiteModuleCategory.{u + 1, u, v, v}
      ((ProEt.topology X).over U) ((constantCoefficientRing X Λ).over U)) _ _
    (RingedSite.Hom.CommRingPresentation.moduleHasDerivedCategory
      ((ProEt.topology X).over U) ((constantCoefficientRing X Λ).over U)) _ _
    (SheafOfModules.RingedSite.moduleCategoryHasMapBifunctor
      ((constantCoefficientRing X Λ).over U))]


variable [∀ U : (RingedSite.ofCommRingSheaf (ProEt.topology X)
      (constantCoefficientRing X Λ)).carrier,
  PreservesFiniteLimits
    (localizedRestriction.{v}
      (RingedSite.ofCommRingSheaf (ProEt.topology X) (constantCoefficientRing X Λ)) U)]
variable [∀ U : (RingedSite.ofCommRingSheaf (ProEt.topology X)
      (constantCoefficientRing X Λ)).carrier,
  PreservesFiniteColimits
    (localizedRestriction.{v}
      (RingedSite.ofCommRingSheaf (ProEt.topology X) (constantCoefficientRing X Λ)) U)]
variable [∀ U : X.ProEt, HasWeakSheafify ((ProEt.topology X).over U) (ModuleCat.{v} Λ)]
variable [∀ {Y : Scheme.{u}} (f : Y ⟶ X) (P : X.ProEtᵒᵖ ⥤ ModuleCat.{v} Λ),
  (ProEt.baseChange f).op.HasLeftKanExtension P]
variable [∀ {Y : Scheme.{u}}, HasWeakSheafify (ProEt.topology Y) (ModuleCat.{v} Λ)]
variable [∀ {Y : Scheme.{u}} (U : Y.ProEt),
  HasWeakSheafify ((ProEt.topology Y).over U) (ModuleCat.{v} Λ)]

/-- Coefficient `ULift` does not change local Tor dimension: the scalar action is transported
through the ring equivalence and the module carriers stay fixed. -/
theorem coefficientLift_locallyHasFiniteTorDimension_iff (K : ProetaleDerived X Λ) :
    ModuleDerived.LocallyHasFiniteTorDimension
      (O := SheafOfModules.CoefficientLift.commRing.{u + 1, u, v, 0}
        (constantCoefficientRing X Λ))
      (toLiftedConstantModuleDerived.{u, v, 0} K) ↔
    ModuleDerived.LocallyHasFiniteTorDimension
      (O := constantCoefficientRing X Λ) (toConstantModuleDerived K) := sorry

/-- Local finite Tor dimension on `D(X_proétale, Λ)` is the covering-local predicate on the
constant-coefficient image. -/
theorem locallyHasFiniteTorDimension_iff (K : ProetaleDerived X Λ) :
    locallyHasFiniteTorDimension.{u, v, 0} K ↔
      ModuleDerived.LocallyHasFiniteTorDimension
    (O := constantCoefficientRing X Λ) (toConstantModuleDerived K) :=
  coefficientLift_locallyHasFiniteTorDimension_iff K

end SameUniverseComparison

end AlgebraicGeometry.Scheme.ProetaleDerived
