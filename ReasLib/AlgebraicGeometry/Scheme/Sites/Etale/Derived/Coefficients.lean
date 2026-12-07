module

public import ReasLib.Algebra.Category.ModuleCat.Sheaf.TensorProduct
public import ReasLib.CategoryTheory.Sites.AbelianTensor
public import Mathlib.Algebra.Homology.DerivedCategory.TStructure
public import Mathlib.CategoryTheory.Sites.Abelian
public import Mathlib.CategoryTheory.Sites.Adjunction
public import Mathlib.CategoryTheory.Sites.Whiskering
public import Mathlib.Algebra.Category.ModuleCat.Sheaf
public import ReasLib.AlgebraicGeometry.Scheme.Sites.Etale.Cohomology.Acyclicity
public import ReasLib.AlgebraicGeometry.Scheme.Sites.Etale.GlobalSections
public import ReasLib.CategoryTheory.DerivedCategory.Functor.TotalRightDerived.Cochain
public import ReasLib.CategoryTheory.Sites.AbelianSheaf.Torsion
public import ReasLib.Algebra.Category.AddCommGrp.Monoidal
public import ReasLib.CategoryTheory.DerivedCategory.Functor.Exact.Equivalence
public import ReasLib.CategoryTheory.DerivedCategory.Functor.Exact.Homology
public import Mathlib.CategoryTheory.ObjectProperty.Equivalence
public import Mathlib.Algebra.Homology.DerivedCategory.Plus
public import Mathlib.GroupTheory.Torsion
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Algebra.Category.ModuleCat.ChangeOfRings

@[expose] public section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Functor CategoryTheory.Sheaf
open AlgebraicGeometry AlgebraicGeometry.Scheme Opposite

noncomputable section

universe u v w z

namespace AlgebraicGeometry.Scheme.Etale

section TorsionModulus

variable (Λ : Type u) [Ring Λ]

/-- A canonical modulus for a coefficient ring: the additive order of its unit.
It is positive for every additively torsion ring, including the zero ring. -/
def etaleCoefficientModulus : ℕ := addOrderOf (1 : Λ)

theorem etaleCoefficientModulus_pos (hΛ : AddMonoid.IsTorsion Λ) :
    0 < etaleCoefficientModulus Λ :=
  (hΛ 1).addOrderOf_pos

theorem etaleCoefficientModulus_nsmul_one :
    etaleCoefficientModulus Λ • (1 : Λ) = 0 :=
  addOrderOf_nsmul_eq_zero _

/-- The same modulus annihilates every module, not just each element of the
coefficient ring separately. No finiteness hypothesis on the module is needed. -/
theorem etaleCoefficientModulus_nsmul (M : Type*) [AddCommMonoid M] [Module Λ M]
    (x : M) : etaleCoefficientModulus Λ • x = 0 := by
  simp only [← Nat.cast_smul_eq_nsmul Λ _ x, ← nsmul_one,
    etaleCoefficientModulus_nsmul_one, zero_smul]

/-- The canonical coefficient map. Its source is `ZMod 0 = ℤ` for rings of
characteristic zero; torsion supplies positivity without making any choice. -/
def etaleCoefficientModulusMap : ZMod (etaleCoefficientModulus Λ) →+* Λ := by
  letI : CharP Λ (etaleCoefficientModulus Λ) := CharP.addOrderOf_one Λ
  exact ZMod.castHom (dvd_refl _) Λ

@[simp] theorem etaleCoefficientModulusMap_natCast (k : ℕ) :
    etaleCoefficientModulusMap Λ k = (k : Λ) :=
  map_natCast _ _

/-- Restricting to the canonical modulus detects isomorphisms of étale sheaves.
The functor is the existing pointwise restriction of scalars, with no chosen
objects or inverses added to the coefficient data. -/
theorem etaleCoefficientModulus_reflectsIsomorphisms (X : Scheme.{u})
    [X.smallEtaleTopology.HasSheafCompose
      (ModuleCat.restrictScalars (etaleCoefficientModulusMap Λ))] :
    (sheafCompose X.smallEtaleTopology
      (ModuleCat.restrictScalars (etaleCoefficientModulusMap Λ))).ReflectsIsomorphisms :=
  inferInstance

end TorsionModulus

namespace Universe

/-- Unfolding `etaleModulePushforward` recovers additivity of the underlying
continuous small-étale module pushforward. -/
instance etaleModulePushforward_additive
    {S T : Scheme.{u}} (h : S ⟶ T) {R : Type v} [Ring R]
    : ((smallEtalePullback h).sheafPushforwardContinuous
      (ModuleCat.{w} R) T.smallEtaleTopology S.smallEtaleTopology).Additive where
  map_add := by
    intro F G α β
    ext U x
    rfl


end Universe

/-- Continuous small-étale pushforward of sheaves of `Λ`-modules. -/
def etaleModulePushforward {X Y : Scheme.{u}} (f : X ⟶ Y) (Λ : Type u)
    [Ring Λ] :
    Sheaf X.smallEtaleTopology (ModuleCat.{u} Λ) ⥤
      Sheaf Y.smallEtaleTopology (ModuleCat.{u} Λ) :=
  (smallEtalePullback f).sheafPushforwardContinuous
    (ModuleCat.{u} Λ) Y.smallEtaleTopology X.smallEtaleTopology

/-- Small-étale module pushforward is continuous sheaf pushforward along
`smallEtalePullback`. -/
theorem etaleModulePushforward_def {X Y : Scheme.{u}} (f : X ⟶ Y) (Λ : Type u)
    [Ring Λ] :
    etaleModulePushforward f Λ =
      (smallEtalePullback f).sheafPushforwardContinuous
        (ModuleCat.{u} Λ) Y.smallEtaleTopology X.smallEtaleTopology := rfl

/-- Precomposition is additive on the actual section maps. This certificate
lives with the continuous pushforward owner and is preferred to the legacy
certificate in `Module.Pushforward.Additive`. -/
instance (priority := 1100) etaleModulePushforward_additive_canonical
    {X Y : Scheme.{u}} (f : X ⟶ Y) (Λ : Type u) [Ring Λ] :
    (etaleModulePushforward f Λ).Additive :=
  Universe.etaleModulePushforward_additive f

/-- Continuous small-étale module pushforward commutes with forgetting from
`Λ`-modules to abelian groups. -/
def etaleModulePushforward_compSheafComposeIso {S T : Scheme.{u}} (h : S ⟶ T)
    (Λ : Type u) [Ring Λ]
    [S.smallEtaleTopology.HasSheafCompose
      (forget₂ (ModuleCat.{u} Λ) AddCommGrpCat.{u})]
    [T.smallEtaleTopology.HasSheafCompose
      (forget₂ (ModuleCat.{u} Λ) AddCommGrpCat.{u})] :
    etaleModulePushforward h Λ ⋙
        sheafCompose T.smallEtaleTopology
          (forget₂ (ModuleCat.{u} Λ) AddCommGrpCat.{u}) ≅
      sheafCompose S.smallEtaleTopology
          (forget₂ (ModuleCat.{u} Λ) AddCommGrpCat.{u}) ⋙
        etaleAbelianPushforward h :=
  Functor.fullyFaithfulCancelRight
    (sheafToPresheaf T.smallEtaleTopology AddCommGrpCat.{u}) (Iso.refl _)

/-- Unfolding `etaleModulePushforward` recovers additivity of the underlying
continuous small-étale module pushforward. -/
instance etaleModulePushforward_sheafPushforwardContinuous_additive
    {S T : Scheme.{u}} (h : S ⟶ T) {R : Type u} [Ring R]
    [hF : (etaleModulePushforward h R).Additive] :
    ((smallEtalePullback h).sheafPushforwardContinuous
      (ModuleCat.{u} R) T.smallEtaleTopology S.smallEtaleTopology).Additive :=
  hF

section Torsion

variable {X : Scheme.{u}} {Λ : Type u} [Ring Λ]
variable [HasSheafify X.smallEtaleTopology (ModuleCat.{u} Λ)]
variable [∀ U : X.Etale,
  HasWeakSheafify (X.smallEtaleTopology.over U) (ModuleCat.{u} Λ)]
variable [HasDerivedCategory (Sheaf X.smallEtaleTopology (ModuleCat.{u} Λ))]
variable [X.smallEtaleTopology.HasSheafCompose
  (forget₂ (ModuleCat.{u} Λ) AddCommGrpCat.{u})]

/-- An object of `D(X_étale, Λ)` has torsion cohomology sheaves when each
homology sheaf is locally torsion after forgetting from `Λ`-modules to abelian
groups. -/
def etaleDerivedIsTorsion (K : DerivedCategory (Sheaf X.smallEtaleTopology (ModuleCat.{u} Λ))) : Prop :=
  ∀ n : ℤ,
    IsLocallyTorsion
      ((sheafCompose X.smallEtaleTopology
          (forget₂ (ModuleCat.{u} Λ) AddCommGrpCat.{u})).obj
        ((DerivedCategory.homologyFunctor
            (Sheaf X.smallEtaleTopology (ModuleCat.{u} Λ)) n).obj K))

/-- Torsion cohomology sheaves are detected degreewise after forgetting to
abelian étale sheaves. -/
theorem etaleDerivedIsTorsion_iff (K : DerivedCategory (Sheaf X.smallEtaleTopology (ModuleCat.{u} Λ))) :
    etaleDerivedIsTorsion K ↔
      ∀ n : ℤ,
        IsLocallyTorsion
          ((sheafCompose X.smallEtaleTopology
              (forget₂ (ModuleCat.{u} Λ) AddCommGrpCat.{u})).obj
            ((DerivedCategory.homologyFunctor
                (Sheaf X.smallEtaleTopology (ModuleCat.{u} Λ)) n).obj K)) := Iff.rfl

end Torsion

section DerivedPushforward

variable {X Y : Scheme.{u}} (f : X ⟶ Y) {Λ : Type u} [Ring Λ]
variable [HasSheafify X.smallEtaleTopology (ModuleCat.{u} Λ)]
variable [∀ U : X.Etale,
  HasWeakSheafify (X.smallEtaleTopology.over U) (ModuleCat.{u} Λ)]
variable [HasDerivedCategory (Sheaf X.smallEtaleTopology (ModuleCat.{u} Λ))]
variable [HasSheafify Y.smallEtaleTopology (ModuleCat.{u} Λ)]
variable [∀ U : Y.Etale,
  HasWeakSheafify (Y.smallEtaleTopology.over U) (ModuleCat.{u} Λ)]
variable [HasDerivedCategory (Sheaf Y.smallEtaleTopology (ModuleCat.{u} Λ))]

/-- Derived small-étale pushforward `Rf_*` of sheaves of `Λ`-modules. -/
def etaleDerivedPushforward
    [((smallEtalePullback f).sheafPushforwardContinuous
        (ModuleCat.{u} Λ) Y.smallEtaleTopology X.smallEtaleTopology).Additive]
    [HasRightDerivedFunctor
      (RightDerived.Cochain.toDerived
        ((smallEtalePullback f).sheafPushforwardContinuous
          (ModuleCat.{u} Λ) Y.smallEtaleTopology X.smallEtaleTopology))
      (HomologicalComplex.quasiIso
        (Sheaf X.smallEtaleTopology (ModuleCat.{u} Λ)) (ComplexShape.up ℤ))] :
    DerivedCategory (Sheaf X.smallEtaleTopology (ModuleCat.{u} Λ)) ⥤ DerivedCategory (Sheaf Y.smallEtaleTopology (ModuleCat.{u} Λ)) :=
  RightDerived.Cochain.functor
    ((smallEtalePullback f).sheafPushforwardContinuous
      (ModuleCat.{u} Λ) Y.smallEtaleTopology X.smallEtaleTopology)

/-- Derived étale pushforward is the cochain-level total right derived functor of
continuous small-étale module pushforward. -/
theorem etaleDerivedPushforward_def
    [((smallEtalePullback f).sheafPushforwardContinuous
        (ModuleCat.{u} Λ) Y.smallEtaleTopology X.smallEtaleTopology).Additive]
    [HasRightDerivedFunctor
      (RightDerived.Cochain.toDerived
        ((smallEtalePullback f).sheafPushforwardContinuous
          (ModuleCat.{u} Λ) Y.smallEtaleTopology X.smallEtaleTopology))
      (HomologicalComplex.quasiIso
        (Sheaf X.smallEtaleTopology (ModuleCat.{u} Λ)) (ComplexShape.up ℤ))] :
    etaleDerivedPushforward f =
      RightDerived.Cochain.functor
        ((smallEtalePullback f).sheafPushforwardContinuous
          (ModuleCat.{u} Λ) Y.smallEtaleTopology X.smallEtaleTopology) := rfl

end DerivedPushforward

section DerivedGamma

variable (X : Scheme.{u}) (Λ : Type u) [Ring Λ]
variable [HasSheafify X.smallEtaleTopology (ModuleCat.{u} Λ)]
variable [∀ U : X.Etale,
  HasWeakSheafify (X.smallEtaleTopology.over U) (ModuleCat.{u} Λ)]
variable [HasDerivedCategory (Sheaf X.smallEtaleTopology (ModuleCat.{u} Λ))]
variable [HasDerivedCategory (ModuleCat.{u} Λ)]
variable [((sheafSections X.smallEtaleTopology (ModuleCat.{u} Λ)).obj
    (op (globalEtale X))).Additive]
variable [HasRightDerivedFunctor
  (RightDerived.Cochain.toDerived
    ((sheafSections X.smallEtaleTopology (ModuleCat.{u} Λ)).obj
      (op (globalEtale X))))
  (HomologicalComplex.quasiIso
    (Sheaf X.smallEtaleTopology (ModuleCat.{u} Λ)) (ComplexShape.up ℤ))]

/-- Derived global sections `RΓ(X, -)` on `D(X_étale, Λ)`, obtained as the
total right derived functor of small-étale module sections at `globalEtale X`. -/
def etaleDerivedGamma :
    DerivedCategory (Sheaf X.smallEtaleTopology (ModuleCat.{u} Λ)) ⥤ DerivedCategory (ModuleCat.{u} Λ) :=
  RightDerived.Cochain.functor
    ((sheafSections X.smallEtaleTopology (ModuleCat.{u} Λ)).obj
      (op (globalEtale X)))

/-- `RΓ(X, -)` is the cochain-level total right derived functor of sections at
the terminal object of `X_étale`. -/
theorem etaleDerivedGamma_def :
    etaleDerivedGamma X Λ =
      RightDerived.Cochain.functor
        ((sheafSections X.smallEtaleTopology (ModuleCat.{u} Λ)).obj
          (op (globalEtale X))) := rfl

end DerivedGamma

namespace Derived

section Admissible

variable (X : Scheme.{u}) (Λ : Type u) [Ring Λ]
variable [HasSheafify X.smallEtaleTopology (ModuleCat.{u} Λ)]
variable [∀ U : X.Etale,
  HasWeakSheafify (X.smallEtaleTopology.over U) (ModuleCat.{u} Λ)]
variable [HasDerivedCategory (Sheaf X.smallEtaleTopology (ModuleCat.{u} Λ))]
variable [X.smallEtaleTopology.HasSheafCompose
  (forget₂ (ModuleCat.{u} Λ) AddCommGrpCat.{u})]

/-- The objects with bounded-below torsion cohomology, together with all objects
when the coefficient ring is additively torsion. -/
def compactSupportAdmissible :
    ObjectProperty (DerivedCategory (Sheaf X.smallEtaleTopology (ModuleCat.{u} Λ))) :=
  fun K ↦ (etaleDerivedIsTorsion K ∧ ∃ n : ℤ, K.IsGE n) ∨ AddMonoid.IsTorsion Λ

/-- An object is admissible exactly when it has bounded-below torsion cohomology
or the coefficient ring is additively torsion. -/
theorem compactSupportAdmissible_iff
    (K : DerivedCategory (Sheaf X.smallEtaleTopology (ModuleCat.{u} Λ))) :
    compactSupportAdmissible X Λ K ↔
      (etaleDerivedIsTorsion K ∧ ∃ n : ℤ, K.IsGE n) ∨ AddMonoid.IsTorsion Λ := Iff.rfl

end Admissible

end Derived

section IntegralCoefficients

/-- The specified integral-module sheafification supplies its weak reflector. -/
instance etaleIntegralModule_hasWeakSheafify (X : Scheme.{u})
    [HasSheafify X.smallEtaleTopology (ModuleCat.{u} (ULift.{u} ℤ))] :
    HasWeakSheafify X.smallEtaleTopology (ModuleCat.{u} (ULift.{u} ℤ)) :=
  HasSheafify.isRightAdjoint

/-- The abelian coefficient reflector is the one specified by `HasSheafify`. -/
instance etaleAbelian_hasWeakSheafify_of_hasSheafify (X : Scheme.{u})
    [HasSheafify X.smallEtaleTopology AddCommGrpCat.{u}] :
    HasWeakSheafify X.smallEtaleTopology AddCommGrpCat.{u} :=
  HasSheafify.isRightAdjoint


/-- The coefficient ring used by the universe-polymorphic module-sheaf owners.
The map to ordinary integers is the explicit `ULift.down` ring equivalence. -/
abbrev etaleIntegralCoefficientEquiv : ULift.{u} ℤ ≃+* ℤ := ULift.ringEquiv

/-- Forgetting the lifted integer action is the canonical coefficient equivalence. -/
instance etaleIntegralForget_isEquivalence :
    (forget₂ (ModuleCat.{u} (ULift.{u} ℤ)) AddCommGrpCat.{u}).IsEquivalence :=
  AddCommGrpCat.integerModuleEquivalence.{u}.isEquivalence_functor

/-- The coefficient equivalence is additive for the native module and group structures. -/
instance etaleIntegralCoefficientFunctor_additive :
    AddCommGrpCat.integerModuleEquivalence.{u}.functor.Additive :=
  ExactFunctor.additive (ExactFunctor.of AddCommGrpCat.integerModuleEquivalence.{u}.functor)

/-- The same additivity law for the preadditive structures supplied by any
abelian structures on the two coefficient categories. -/
instance etaleIntegralCoefficientFunctor_additive_abelian
    [a : Abelian (ModuleCat.{u} (ULift.{u} ℤ))] [b : Abelian AddCommGrpCat.{u}] :
    @CategoryTheory.Functor.Additive (ModuleCat.{u} (ULift.{u} ℤ)) AddCommGrpCat.{u} _ _
      a.toPreadditive b.toPreadditive AddCommGrpCat.integerModuleEquivalence.{u}.functor :=
  ExactFunctor.additive (ExactFunctor.of AddCommGrpCat.integerModuleEquivalence.{u}.functor)

/-- Use the actual adjoint equivalence to preserve the sheaf limits.  This
does not require the module category to have limits in the larger site universe. -/
instance (priority := 11000) etaleIntegralForget_hasSheafCompose (X : Scheme.{u}) :
    X.smallEtaleTopology.HasSheafCompose
      (forget₂ (ModuleCat.{u} (ULift.{u} ℤ)) AddCommGrpCat.{u}) :=
  @hasSheafCompose_of_preservesLimitsOfSize _ _ _ _ _ _ X.smallEtaleTopology
    AddCommGrpCat.integerModuleEquivalence.{u}.functor
    AddCommGrpCat.integerModuleEquivalence.{u}.symm.toAdjunction.rightAdjoint_preservesLimits

/-- The inverse integral coefficient functor also preserves sheaves by its
specified adjunction, independently of the size of the site. -/
instance (priority := 11000) etaleIntegralInverse_hasSheafCompose (X : Scheme.{u}) :
    X.smallEtaleTopology.HasSheafCompose AddCommGrpCat.integerModuleEquivalence.{u}.inverse :=
  @hasSheafCompose_of_preservesLimitsOfSize _ _ _ _ _ _ X.smallEtaleTopology
    AddCommGrpCat.integerModuleEquivalence.{u}.inverse
    AddCommGrpCat.integerModuleEquivalence.{u}.toAdjunction.rightAdjoint_preservesLimits

/-- Integer-module sheaves and abelian sheaves, using the same coefficient
equivalence as the integer tensor owner.  Both functors act sectionwise. -/
def etaleIntegralSheafEquivalence (X : Scheme.{u}) :
    Sheaf X.smallEtaleTopology (ModuleCat.{u} (ULift.{u} ℤ)) ≌
      Sheaf X.smallEtaleTopology AddCommGrpCat.{u} where
  functor := @sheafCompose _ _ _ _ _ _ X.smallEtaleTopology
    AddCommGrpCat.integerModuleEquivalence.{u}.functor (etaleIntegralForget_hasSheafCompose X)
  inverse := sheafCompose X.smallEtaleTopology AddCommGrpCat.integerModuleEquivalence.{u}.inverse
  unitIso := NatIso.ofComponents
    (fun F ↦ ObjectProperty.isoMk _
      (isoWhiskerLeft F.obj AddCommGrpCat.integerModuleEquivalence.{u}.unitIso))
    (by
      intro F G α
      apply ObjectProperty.hom_ext
      apply NatTrans.ext
      funext U
      exact AddCommGrpCat.integerModuleEquivalence.{u}.unitIso.hom.naturality (α.hom.app U))
  counitIso := NatIso.ofComponents
    (fun F ↦ ObjectProperty.isoMk _
      (isoWhiskerLeft F.obj AddCommGrpCat.integerModuleEquivalence.{u}.counitIso))
    (by
      intro F G α
      apply ObjectProperty.hom_ext
      apply NatTrans.ext
      funext U
      exact AddCommGrpCat.integerModuleEquivalence.{u}.counitIso.hom.naturality (α.hom.app U))
  functor_unitIso_comp F := by
    apply ObjectProperty.hom_ext
    apply NatTrans.ext
    funext U
    exact AddCommGrpCat.integerModuleEquivalence.{u}.functor_unit_comp (F.obj.obj U)

/-- The forward coefficient functor is the actual forgetful functor. -/
theorem etaleIntegralSheafEquivalence_functor (X : Scheme.{u}) :
    (etaleIntegralSheafEquivalence X).functor =
      sheafCompose X.smallEtaleTopology
        (forget₂ (ModuleCat.{u} (ULift.{u} ℤ)) AddCommGrpCat.{u}) := rfl

/-- Integral coefficient change is additive for arbitrary abelian structures
on the two sheaf categories as well as for their native structures. -/
instance etaleIntegralSheafEquivalence_additive_abelian (X : Scheme.{u})
    [a : Abelian (Sheaf X.smallEtaleTopology (ModuleCat.{u} (ULift.{u} ℤ)))]
    [b : Abelian (Sheaf X.smallEtaleTopology AddCommGrpCat.{u})] :
    @CategoryTheory.Functor.Additive
      (Sheaf X.smallEtaleTopology (ModuleCat.{u} (ULift.{u} ℤ)))
      (Sheaf X.smallEtaleTopology AddCommGrpCat.{u}) _ _
      a.toPreadditive b.toPreadditive (etaleIntegralSheafEquivalence X).functor :=
  ExactFunctor.additive (ExactFunctor.of (etaleIntegralSheafEquivalence X).functor)

section OrdinaryIntegralTensor

open CategoryTheory.MonoidalCategory

variable (X : Scheme.{u})
variable [HasSheafify X.smallEtaleTopology (ModuleCat.{u} (ULift.{u} ℤ))]
variable [HasSheafify X.smallEtaleTopology AddCommGrpCat.{u}]

local instance : HasWeakSheafify X.smallEtaleTopology AddCommGrpCat.{u} :=
  HasSheafify.isRightAdjoint

local instance : MonoidalCategory (Sheaf X.smallEtaleTopology AddCommGrpCat.{u}) :=
  abelianTensorMonoidalCategory X.smallEtaleTopology


local instance (priority := 20000) : X.smallEtaleTopology.HasSheafCompose
    AddCommGrpCat.integerModuleEquivalence.{u}.functor :=
  etaleIntegralForget_hasSheafCompose X

/-- Pointwise coefficient comparison, before either sheafification. -/
def etaleIntegralTensorPresheafComparison
    (F G : Sheaf X.smallEtaleTopology (ModuleCat.{u} (ULift.{u} ℤ))) :
    ModuleCat.TensorProduct.Presheaf.obj F.obj G.obj ⋙
        AddCommGrpCat.integerModuleEquivalence.{u}.functor ⟶
      ((etaleIntegralSheafEquivalence X).functor.obj F).obj ⊗
        ((etaleIntegralSheafEquivalence X).functor.obj G).obj where
  app U := AddCommGrpCat.integerTensorComparison (F.obj.obj U) (G.obj.obj U)
  naturality U V f := by
    have hmap : (ModuleCat.TensorProduct.Presheaf.obj F.obj G.obj).map f =
        F.obj.map f ⊗ₘ G.obj.map f := by
      apply ModuleCat.hom_ext
      apply _root_.TensorProduct.ext'
      intro m n
      rfl
    change AddCommGrpCat.integerModuleEquivalence.functor.map
      ((ModuleCat.TensorProduct.Presheaf.obj F.obj G.obj).map f) ≫ _ = _
    rw [hmap]
    exact AddCommGrpCat.integerTensorComparison_naturality (F.obj.map f) (G.obj.map f)

/-- The sheafification unit after pointwise change of coefficients. -/
def etaleIntegralTensorUnit
    (F G : Sheaf X.smallEtaleTopology (ModuleCat.{u} (ULift.{u} ℤ))) :
    ModuleCat.TensorProduct.Presheaf.obj F.obj G.obj ⋙
        AddCommGrpCat.integerModuleEquivalence.{u}.functor ⟶
      (((etaleIntegralSheafEquivalence X).functor.obj F) ⊗
        ((etaleIntegralSheafEquivalence X).functor.obj G)).obj :=
  etaleIntegralTensorPresheafComparison X F G ≫
    toSheafify X.smallEtaleTopology _ ≫
    (abelianTensorIsoSheafify X.smallEtaleTopology
      ((etaleIntegralSheafEquivalence X).functor.obj F)
      ((etaleIntegralSheafEquivalence X).functor.obj G)).inv.hom

/-- Descend the sectionwise map via the module sheafification adjunction.
The unit and counit here belong to the already specified coefficient equivalence. -/
def etaleIntegralTensorComparison
    (F G : Sheaf X.smallEtaleTopology (ModuleCat.{u} (ULift.{u} ℤ))) :
    (etaleIntegralSheafEquivalence X).functor.obj
        (ModuleCat.TensorProduct.Sheaf.obj X.smallEtaleTopology (ULift.{u} ℤ) F G) ⟶
      (etaleIntegralSheafEquivalence X).functor.obj F ⊗
        (etaleIntegralSheafEquivalence X).functor.obj G :=
  (etaleIntegralSheafEquivalence X).functor.map
    ((sheafificationAdjunction X.smallEtaleTopology
      (ModuleCat.{u} (ULift.{u} ℤ))).homEquiv _
        ((etaleIntegralSheafEquivalence X).inverse.obj
          ((etaleIntegralSheafEquivalence X).functor.obj F ⊗
            (etaleIntegralSheafEquivalence X).functor.obj G)) |>.symm
        ((isoWhiskerLeft (ModuleCat.TensorProduct.Presheaf.obj F.obj G.obj)
            AddCommGrpCat.integerModuleEquivalence.{u}.unitIso).hom ≫
          (Functor.associator (ModuleCat.TensorProduct.Presheaf.obj F.obj G.obj)
            AddCommGrpCat.integerModuleEquivalence.{u}.functor
            AddCommGrpCat.integerModuleEquivalence.{u}.inverse).inv ≫
          CategoryTheory.Functor.whiskerRight (etaleIntegralTensorUnit X F G)
            AddCommGrpCat.integerModuleEquivalence.{u}.inverse)) ≫
    (etaleIntegralSheafEquivalence X).counitIso.hom.app _

set_option backward.isDefEq.respectTransparency false in
/-- Normalization against the two sheafification units. -/
theorem etaleIntegralTensorComparison_unit
    (F G : Sheaf X.smallEtaleTopology (ModuleCat.{u} (ULift.{u} ℤ))) :
    whiskerRight (toSheafify X.smallEtaleTopology
        (ModuleCat.TensorProduct.Presheaf.obj F.obj G.obj))
        AddCommGrpCat.integerModuleEquivalence.{u}.functor ≫
      (etaleIntegralTensorComparison X F G).hom = etaleIntegralTensorUnit X F G := by
  let E := AddCommGrpCat.integerModuleEquivalence.{u}
  let P := ModuleCat.TensorProduct.Presheaf.obj F.obj G.obj
  let T := (etaleIntegralSheafEquivalence X).functor.obj F ⊗
    (etaleIntegralSheafEquivalence X).functor.obj G
  let η := etaleIntegralTensorUnit X F G
  let η' := (isoWhiskerLeft P E.unitIso).hom ≫
    (Functor.associator P E.functor E.inverse).inv ≫ whiskerRight η E.inverse
  have h := ((sheafificationAdjunction X.smallEtaleTopology
    (ModuleCat.{u} (ULift.{u} ℤ))).homEquiv P
      ((etaleIntegralSheafEquivalence X).inverse.obj T)).apply_symm_apply η'
  rw [Adjunction.homEquiv_unit] at h
  apply NatTrans.ext
  funext U
  change E.functor.map ((toSheafify X.smallEtaleTopology P).app U) ≫
    (E.functor.map _ ≫ E.counitIso.hom.app (T.obj.obj U)) = η.app U
  rw [← Category.assoc, ← E.functor.map_comp]
  rw [← NatTrans.comp_app]
  erw [h]
  change E.functor.map ((E.unitIso.app (P.obj U)).hom ≫
    (𝟙 _ ≫ E.inverse.map (η.app U))) ≫ E.counitIso.hom.app _ = _
  simp only [Category.id_comp, Functor.map_comp, Category.assoc]
  erw [E.counitIso.hom.naturality (η.app U)]
  change E.functor.map (E.unitIso.app (P.obj U)).hom ≫
    (E.counitIso.hom.app (E.functor.obj (P.obj U)) ≫ η.app U) = η.app U
  rw [← Category.assoc]
  exact (congrArg (fun k => k ≫ η.app U) (E.functor_unit_comp (P.obj U))).trans
    (Category.id_comp (η.app U))

set_option backward.isDefEq.respectTransparency false in
/-- Changing integral coefficients preserves the universal property of module
sheafification. Equality can therefore be checked on its original sections. -/
theorem etaleIntegralSheafify_hom_ext
    (P : X.Etaleᵒᵖ ⥤ ModuleCat.{u} (ULift.{u} ℤ))
    {T : Sheaf X.smallEtaleTopology AddCommGrpCat.{u}}
    (a b : (etaleIntegralSheafEquivalence X).functor.obj
      ((presheafToSheaf X.smallEtaleTopology (ModuleCat.{u} (ULift.{u} ℤ))).obj P) ⟶ T)
    (h : whiskerRight (toSheafify X.smallEtaleTopology P)
      AddCommGrpCat.integerModuleEquivalence.{u}.functor ≫ a.hom =
      whiskerRight (toSheafify X.smallEtaleTopology P)
      AddCommGrpCat.integerModuleEquivalence.{u}.functor ≫ b.hom) : a = b := by
  let E := AddCommGrpCat.integerModuleEquivalence.{u}
  letI := Sheaf.preservesSheafification_of_adjunction X.smallEtaleTopology E.toAdjunction
  apply ObjectProperty.hom_ext
  apply (cancel_epi (sheafifyComposeIso X.smallEtaleTopology E.functor P).hom).mp
  apply sheafify_hom_ext _ _ _ T.property
  simpa only [← Category.assoc, sheafComposeIso_hom_fac] using h

set_option backward.isDefEq.respectTransparency false in
/-- The specified descent is also the composite of the canonical
coefficient/sheafification isomorphism and the sheafified sectionwise map. -/
theorem etaleIntegralTensorComparison_factorization
    (F G : Sheaf X.smallEtaleTopology (ModuleCat.{u} (ULift.{u} ℤ))) :
    (etaleIntegralTensorComparison X F G).hom =
      (sheafifyComposeIso X.smallEtaleTopology
        AddCommGrpCat.integerModuleEquivalence.{u}.functor
        (ModuleCat.TensorProduct.Presheaf.obj F.obj G.obj)).inv ≫
      sheafifyMap X.smallEtaleTopology (etaleIntegralTensorPresheafComparison X F G) ≫
      (abelianTensorIsoSheafify X.smallEtaleTopology
        ((etaleIntegralSheafEquivalence X).functor.obj F)
        ((etaleIntegralSheafEquivalence X).functor.obj G)).inv.hom := by
  let E := AddCommGrpCat.integerModuleEquivalence.{u}
  apply congrArg (fun f => f.hom) (etaleIntegralSheafify_hom_ext X
    (ModuleCat.TensorProduct.Presheaf.obj F.obj G.obj)
    (etaleIntegralTensorComparison X F G) ⟨_⟩ ?_)
  rw [etaleIntegralTensorComparison_unit]
  simp only [etaleIntegralTensorUnit, ← Category.assoc,
    sheafComposeIso_inv_fac, ← toSheafify_naturality]

/-- On a pure tensor, the comparison is the abelian sheafification unit
applied to the same two sections, with the equivalence units transporting their actions. -/
theorem etaleIntegralTensorComparison_tmul
    (F G : Sheaf X.smallEtaleTopology (ModuleCat.{u} (ULift.{u} ℤ)))
    (U : X.Etaleᵒᵖ) (m : F.obj.obj U) (n : G.obj.obj U) :
    ((etaleIntegralTensorComparison X F G).hom.app U).hom
      ((toSheafify X.smallEtaleTopology
        (ModuleCat.TensorProduct.Presheaf.obj F.obj G.obj)).app U
          (_root_.TensorProduct.tmul (ULift.{u} ℤ) m n)) =
      ((abelianTensorIsoSheafify X.smallEtaleTopology
        ((etaleIntegralSheafEquivalence X).functor.obj F)
        ((etaleIntegralSheafEquivalence X).functor.obj G)).inv.hom.app U).hom
        ((toSheafify X.smallEtaleTopology
          (((etaleIntegralSheafEquivalence X).functor.obj F).obj ⊗
            ((etaleIntegralSheafEquivalence X).functor.obj G).obj)).app U
          (_root_.TensorProduct.tmul (ULift.{u} ℤ)
            ((AddCommGrpCat.integerModuleEquivalence.{u}.unitIso.app (F.obj.obj U)).hom m)
            ((AddCommGrpCat.integerModuleEquivalence.{u}.unitIso.app (G.obj.obj U)).hom n))) := by
  exact congrArg (fun t => (t.app U).hom (_root_.TensorProduct.tmul (ULift.{u} ℤ) m n))
    (etaleIntegralTensorComparison_unit X F G)

set_option backward.isDefEq.respectTransparency false in
private theorem integralTensorSheafify_naturality
    {F F' G G' : Sheaf X.smallEtaleTopology AddCommGrpCat.{u}}
    (f : F ⟶ F') (g : G ⟶ G') :
    (presheafToSheaf X.smallEtaleTopology AddCommGrpCat.{u}).map (f.hom ⊗ₘ g.hom) ≫
      (abelianTensorIsoSheafify X.smallEtaleTopology F' G').inv =
    (abelianTensorIsoSheafify X.smallEtaleTopology F G).inv ≫ (f ⊗ₘ g) := by
  let S := presheafToSheaf X.smallEtaleTopology AddCommGrpCat.{u}
  let ε := (sheafificationAdjunction X.smallEtaleTopology AddCommGrpCat.{u}).counit
  have hf : f ≫ (asIso (ε.app F')).inv = (asIso (ε.app F)).inv ≫ S.map f.hom := by
    rw [Iso.comp_inv_eq, Category.assoc, eq_comm, Iso.inv_comp_eq]
    exact ε.naturality f
  have hg : g ≫ (asIso (ε.app G')).inv = (asIso (ε.app G)).inv ≫ S.map g.hom := by
    rw [Iso.comp_inv_eq, Category.assoc, eq_comm, Iso.inv_comp_eq]
    exact ε.naturality g
  rw [Iso.comp_inv_eq, Category.assoc, eq_comm, Iso.inv_comp_eq]
  change (f ⊗ₘ g) ≫
      (((asIso (ε.app F')).inv ⊗ₘ (asIso (ε.app G')).inv) ≫
        Functor.LaxMonoidal.μ S F'.obj G'.obj) =
    (((asIso (ε.app F)).inv ⊗ₘ (asIso (ε.app G)).inv) ≫
      Functor.LaxMonoidal.μ S F.obj G.obj) ≫ S.map (f.hom ⊗ₘ g.hom)
  rw [← Category.assoc, tensorHom_comp_tensorHom, hf, hg,
    ← tensorHom_comp_tensorHom, Category.assoc,
    Functor.LaxMonoidal.μ_natural, ← Category.assoc]
  rfl

set_option backward.isDefEq.respectTransparency false in
/-- Naturality of the specified ordinary tensor comparison in both inputs. -/
theorem etaleIntegralTensorComparison_naturality
    {F F' G G' : Sheaf X.smallEtaleTopology (ModuleCat.{u} (ULift.{u} ℤ))}
    (f : F ⟶ F') (g : G ⟶ G') :
    (etaleIntegralSheafEquivalence X).functor.map
        ((presheafToSheaf X.smallEtaleTopology (ModuleCat.{u} (ULift.{u} ℤ))).map
          (ModuleCat.TensorProduct.Presheaf.hom f.hom g.hom)) ≫
        etaleIntegralTensorComparison X F' G' =
      etaleIntegralTensorComparison X F G ≫
        ((etaleIntegralSheafEquivalence X).functor.map f ⊗ₘ
          (etaleIntegralSheafEquivalence X).functor.map g) := by
  let E := AddCommGrpCat.integerModuleEquivalence.{u}.functor
  let p := ModuleCat.TensorProduct.Presheaf.hom f.hom g.hom
  let a := (etaleIntegralSheafEquivalence X).functor.map f
  let b := (etaleIntegralSheafEquivalence X).functor.map g
  have hp : whiskerRight p E ≫ etaleIntegralTensorPresheafComparison X F' G' =
      etaleIntegralTensorPresheafComparison X F G ≫ (a.hom ⊗ₘ b.hom) := by
    apply NatTrans.ext
    funext U
    have hmap : p.app U = f.hom.app U ⊗ₘ g.hom.app U := by
      apply ModuleCat.hom_ext
      apply _root_.TensorProduct.ext'
      intro m n
      rfl
    change E.map (p.app U) ≫ _ = _
    rw [hmap]
    exact AddCommGrpCat.integerTensorComparison_naturality (f.hom.app U) (g.hom.app U)
  have ht := congrArg (fun k => k.hom) (integralTensorSheafify_naturality X a b)
  change sheafifyMap X.smallEtaleTopology (a.hom ⊗ₘ b.hom) ≫ _ = _ at ht
  apply etaleIntegralSheafify_hom_ext X
    (ModuleCat.TensorProduct.Presheaf.obj F.obj G.obj)
  change whiskerRight (toSheafify X.smallEtaleTopology _) E ≫
      (whiskerRight (sheafifyMap X.smallEtaleTopology p) E ≫
        (etaleIntegralTensorComparison X F' G').hom) =
    whiskerRight (toSheafify X.smallEtaleTopology _) E ≫
      ((etaleIntegralTensorComparison X F G).hom ≫ (a ⊗ₘ b).hom)
  rw [← Category.assoc, ← whiskerRight_comp, ← toSheafify_naturality,
    whiskerRight_comp, Category.assoc, etaleIntegralTensorComparison_unit,
    ← Category.assoc]
  erw [etaleIntegralTensorComparison_unit X F G]
  dsimp only [etaleIntegralTensorUnit]
  rw [← Category.assoc, ← Category.assoc, hp]
  simp only [Category.assoc]
  rw [toSheafify_naturality_assoc, ht]
  rfl

set_option backward.isDefEq.respectTransparency false in
/-- The pointwise integral tensor isomorphisms induce an isomorphism after
sheafification. This named certificate is kept separate from the forward data. -/
theorem etaleIntegralTensorComparison_isIso
    (F G : Sheaf X.smallEtaleTopology (ModuleCat.{u} (ULift.{u} ℤ))) :
    IsIso (etaleIntegralTensorComparison X F G) := by
  letI : IsIso (etaleIntegralTensorPresheafComparison X F G) := by
    rw [NatTrans.isIso_iff_isIso_app]
    intro U
    exact AddCommGrpCat.integerTensorComparison_isIso (F.obj.obj U) (G.obj.obj U)
  rw [← isIso_iff_of_reflects_iso _
    (sheafToPresheaf X.smallEtaleTopology AddCommGrpCat.{u})]
  change IsIso (etaleIntegralTensorComparison X F G).hom
  rw [etaleIntegralTensorComparison_factorization]
  infer_instance

end OrdinaryIntegralTensor

namespace Kunneth

open CategoryTheory.MonoidalCategory

section OrdinaryIntegralCoefficients

variable (A : Scheme.{u})
variable [HasSheafify A.smallEtaleTopology (ModuleCat.{u} (ULift.{u} ℤ))]
variable [HasSheafify A.smallEtaleTopology AddCommGrpCat.{u}]

local instance : HasWeakSheafify A.smallEtaleTopology AddCommGrpCat.{u} :=
  HasSheafify.isRightAdjoint

local instance : MonoidalCategory (Sheaf A.smallEtaleTopology AddCommGrpCat.{u}) :=
  abelianTensorMonoidalCategory A.smallEtaleTopology


/-- The ordinary tensor coefficient bridge as a natural transformation in two
variables. It is independent of all derived tensor existence hypotheses. -/
def integralOrdinaryTensorComparison :
    uncurry.obj (ModuleCat.TensorProduct.Sheaf.functor A.smallEtaleTopology (ULift.{u} ℤ)) ⋙
        (etaleIntegralSheafEquivalence A).functor ⟶
      ((etaleIntegralSheafEquivalence A).functor.prod
        (etaleIntegralSheafEquivalence A).functor) ⋙
        uncurry.obj (curriedTensor (Sheaf A.smallEtaleTopology AddCommGrpCat.{u})) where
  app FG := etaleIntegralTensorComparison A FG.1 FG.2
  naturality FG FG' fg := by
    change (etaleIntegralSheafEquivalence A).functor.map
      ((presheafToSheaf A.smallEtaleTopology (ModuleCat.{u} (ULift.{u} ℤ))).map
        ((ModuleCat.TensorProduct.Presheaf.functor.map fg.1.hom).app FG.2.obj) ≫
       (presheafToSheaf A.smallEtaleTopology (ModuleCat.{u} (ULift.{u} ℤ))).map
        ((ModuleCat.TensorProduct.Presheaf.functor.obj FG'.1.obj).map fg.2.hom)) ≫ _ =
      _ ≫ ((etaleIntegralSheafEquivalence A).functor.map fg.1 ▷
        (etaleIntegralSheafEquivalence A).functor.obj FG.2 ≫
        (etaleIntegralSheafEquivalence A).functor.obj FG'.1 ◁
          (etaleIntegralSheafEquivalence A).functor.map fg.2)
    rw [← Functor.map_comp, ← tensorHom_def]
    exact etaleIntegralTensorComparison_naturality A fg.1 fg.2

/-- The coefficient-category bridge uses the same sectionwise normalization. -/
def integralOrdinaryModuleTensorComparison :
    uncurry.obj (ModuleCat.TensorProduct.functor.{u, u, u} (ULift.{u} ℤ)) ⋙
        AddCommGrpCat.integerModuleEquivalence.{u}.functor ⟶
      (AddCommGrpCat.integerModuleEquivalence.{u}.functor.prod
        AddCommGrpCat.integerModuleEquivalence.{u}.functor) ⋙
        uncurry.obj (curriedTensor AddCommGrpCat.{u}) where
  app MN := AddCommGrpCat.integerTensorComparison MN.1 MN.2
  naturality MN MN' fg := by
    change AddCommGrpCat.integerModuleEquivalence.functor.map (_ ≫ _) ≫ _ =
      _ ≫ (AddCommGrpCat.integerModuleEquivalence.functor.map fg.1 ▷
        AddCommGrpCat.integerModuleEquivalence.functor.obj MN.2 ≫
        AddCommGrpCat.integerModuleEquivalence.functor.obj MN'.1 ◁
          AddCommGrpCat.integerModuleEquivalence.functor.map fg.2)
    rw [← tensorHom_def]
    have hmap : (uncurry.obj (ModuleCat.TensorProduct.functor.{u, u, u}
        (ULift.{u} ℤ))).map fg = fg.1 ⊗ₘ fg.2 := by
      apply ModuleCat.hom_ext
      apply _root_.TensorProduct.ext'
      intro m n
      rfl
    change AddCommGrpCat.integerModuleEquivalence.functor.map
      ((uncurry.obj (ModuleCat.TensorProduct.functor.{u, u, u} (ULift.{u} ℤ))).map fg) ≫ _ = _
    rw [hmap]
    exact AddCommGrpCat.integerTensorComparison_naturality fg.1 fg.2

end OrdinaryIntegralCoefficients

end Kunneth

variable (X : Scheme.{u})
variable [HasSheafify X.smallEtaleTopology (ModuleCat.{u} (ULift.{u} ℤ))]
variable [∀ U : X.Etale,
  HasWeakSheafify (X.smallEtaleTopology.over U) (ModuleCat.{u} (ULift.{u} ℤ))]
variable [HasSheafify X.smallEtaleTopology AddCommGrpCat.{u}]
variable [HasDerivedCategory.{w} (Sheaf X.smallEtaleTopology (ModuleCat.{u} (ULift.{u} ℤ)))]
variable [HasDerivedCategory.{w} (Sheaf X.smallEtaleTopology AddCommGrpCat.{u})]

/-- The sectionwise integral coefficient functor is additive by exactness
of the actual sheaf equivalence. -/
instance etaleIntegralSheafEquivalence_additive :
    (etaleIntegralSheafEquivalence X).functor.Additive :=
  ExactFunctor.additive (ExactFunctor.of (etaleIntegralSheafEquivalence X).functor)

/-- The integral coefficient equivalence on unbounded derived categories,
obtained by localizing the actual sectionwise functors in both directions. -/
def etaleIntegralDerivedEquivalence :
    DerivedCategory (Sheaf X.smallEtaleTopology (ModuleCat.{u} (ULift.{u} ℤ))) ≌
      DerivedCategory (Sheaf X.smallEtaleTopology AddCommGrpCat.{u}) :=
  (etaleIntegralSheafEquivalence X).mapDerivedCategory

/-- Cohomology of the actual integral coefficient functor is the underlying
abelian sheaf of module cohomology. -/
def etaleIntegralDerivedHomologyIso (n : ℤ) :
    (etaleIntegralDerivedEquivalence X).functor ⋙
        DerivedCategory.homologyFunctor (Sheaf X.smallEtaleTopology AddCommGrpCat.{u}) n ≅
      DerivedCategory.homologyFunctor
          (Sheaf X.smallEtaleTopology (ModuleCat.{u} (ULift.{u} ℤ))) n ⋙
        (etaleIntegralSheafEquivalence X).functor :=
  Functor.MapDerivedCategory.homologyFunctorIso
    (etaleIntegralSheafEquivalence X).functor n

/-- Integral coefficient change preserves and detects each lower cohomological bound. -/
theorem etaleIntegralDerived_isGE_iff
    (K : DerivedCategory (Sheaf X.smallEtaleTopology (ModuleCat.{u} (ULift.{u} ℤ))))
    (n : ℤ) :
    ((etaleIntegralDerivedEquivalence X).functor.obj K).IsGE n ↔ K.IsGE n := by
  simp only [DerivedCategory.isGE_iff]
  apply forall_congr'
  intro i
  apply forall_congr'
  intro hi
  refine ((etaleIntegralDerivedHomologyIso X i).app K).isZero_iff.trans ?_
  constructor
  · intro h
    change IsZero ((etaleIntegralSheafEquivalence X).functor.obj
      ((DerivedCategory.homologyFunctor
        (Sheaf X.smallEtaleTopology (ModuleCat.{u} (ULift.{u} ℤ))) i).obj K)) at h
    rw [IsZero.iff_id_eq_zero] at h ⊢
    apply (etaleIntegralSheafEquivalence X).functor.map_injective
    rw [CategoryTheory.Functor.map_id, CategoryTheory.Functor.map_zero]
    exact h
  · intro h
    exact (etaleIntegralSheafEquivalence X).functor.map_isZero h

/-- The same sectionwise coefficient equivalence restricted to `D⁺`. -/
def etaleIntegralDerivedPlusEquivalence :
    DerivedCategory.Plus (Sheaf X.smallEtaleTopology (ModuleCat.{u} (ULift.{u} ℤ))) ≌
      DerivedCategory.Plus (Sheaf X.smallEtaleTopology AddCommGrpCat.{u}) :=
  (etaleIntegralDerivedEquivalence X).congrFullSubcategory (by
    funext K
    apply propext
    change (∃ n : ℤ, ((etaleIntegralDerivedEquivalence X).functor.obj K).IsGE n) ↔
      ∃ n : ℤ, K.IsGE n
    exact exists_congr (fun n ↦ etaleIntegralDerived_isGE_iff X K n))

/-- The bounded-below coefficient equivalence is the restriction of the
unbounded one along the actual inclusions. -/
def etaleIntegralDerivedPlusInclusionIso :
    (etaleIntegralDerivedPlusEquivalence X).functor ⋙ DerivedCategory.Plus.ι ≅
      DerivedCategory.Plus.ι ⋙ (etaleIntegralDerivedEquivalence X).functor := Iso.refl _

/-- Local torsion is unchanged by an isomorphism of abelian étale sheaves.
The same cover and the same annihilating integer work after applying the
sectionwise additive isomorphism. -/
theorem etaleIntegral_locallyTorsion_of_iso
    {F G : Sheaf X.smallEtaleTopology AddCommGrpCat.{u}} (e : F ≅ G)
    (hF : IsLocallyTorsion F) : IsLocallyTorsion G := by
  intro U s
  obtain ⟨T, hT⟩ := hF U ((e.inv.hom.app (op U)).hom s)
  refine ⟨T, fun I ↦ ?_⟩
  obtain ⟨n, hn, hz⟩ := isOfFinAddOrder_iff_nsmul_eq_zero.mp (hT I)
  refine isOfFinAddOrder_iff_nsmul_eq_zero.mpr ⟨n, hn, ?_⟩
  have hs : (e.hom.hom.app (op U)).hom ((e.inv.hom.app (op U)).hom s) = s := by
    exact congrArg (fun t : G ⟶ G ↦ (t.hom.app (op U)).hom s) e.inv_hom_id
  have he := congrArg (fun t ↦ t ((e.inv.hom.app (op U)).hom s))
    (e.hom.hom.naturality I.f.op)
  change (e.hom.hom.app _).hom
      (F.obj.map I.f.op ((e.inv.hom.app (op U)).hom s)) =
    G.obj.map I.f.op ((e.hom.hom.app (op U)).hom ((e.inv.hom.app (op U)).hom s)) at he
  rw [hs] at he
  have hz' := congrArg (e.hom.hom.app _).hom hz
  simpa only [_root_.map_nsmul, _root_.map_zero, he] using hz'

/-- Torsion in integral module cohomology is precisely local torsion in
the cohomology of the corresponding abelian derived object. -/
theorem etaleIntegralDerived_isTorsion_iff
    (K : DerivedCategory (Sheaf X.smallEtaleTopology (ModuleCat.{u} (ULift.{u} ℤ)))) :
    etaleDerivedIsTorsion.{u, w} K ↔
      ∀ n : ℤ, IsLocallyTorsion
        ((DerivedCategory.homologyFunctor (Sheaf X.smallEtaleTopology AddCommGrpCat.{u}) n).obj
          ((etaleIntegralDerivedEquivalence X).functor.obj K)) := by
  constructor
  · intro h n
    exact etaleIntegral_locallyTorsion_of_iso X
      ((etaleIntegralDerivedHomologyIso X n).app K).symm (h n)
  · intro h n
    exact etaleIntegral_locallyTorsion_of_iso X
      ((etaleIntegralDerivedHomologyIso X n).app K) (h n)

end IntegralCoefficients

end AlgebraicGeometry.Scheme.Etale

end


noncomputable section

namespace AlgebraicGeometry.Scheme.Etale.Universe

/-- Continuous small-étale pushforward of sheaves of `Λ`-modules. -/
abbrev etaleModulePushforward {X Y : Scheme.{u}} (f : X ⟶ Y) (Λ : Type v)
    [Ring Λ] :
    Sheaf X.smallEtaleTopology (ModuleCat.{w} Λ) ⥤
      Sheaf Y.smallEtaleTopology (ModuleCat.{w} Λ) :=
  (smallEtalePullback f).sheafPushforwardContinuous
    (ModuleCat.{w} Λ) Y.smallEtaleTopology X.smallEtaleTopology

/-- Small-étale module pushforward is continuous sheaf pushforward along
`smallEtalePullback`. -/
theorem etaleModulePushforward_def {X Y : Scheme.{u}} (f : X ⟶ Y) (Λ : Type v)
    [Ring Λ] :
    etaleModulePushforward f Λ =
      (smallEtalePullback f).sheafPushforwardContinuous
        (ModuleCat.{w} Λ) Y.smallEtaleTopology X.smallEtaleTopology := rfl

/-- Continuous small-étale module pushforward commutes with forgetting from
`Λ`-modules to abelian groups. -/
def etaleModulePushforward_compSheafComposeIso {S T : Scheme.{u}} (h : S ⟶ T)
    (Λ : Type v) [Ring Λ]
    [S.smallEtaleTopology.HasSheafCompose
      (forget₂ (ModuleCat.{w} Λ) AddCommGrpCat.{w})]
    [T.smallEtaleTopology.HasSheafCompose
      (forget₂ (ModuleCat.{w} Λ) AddCommGrpCat.{w})] :
    etaleModulePushforward h Λ ⋙
        sheafCompose T.smallEtaleTopology
          (forget₂ (ModuleCat.{w} Λ) AddCommGrpCat.{w}) ≅
      sheafCompose S.smallEtaleTopology
          (forget₂ (ModuleCat.{w} Λ) AddCommGrpCat.{w}) ⋙
        (smallEtalePullback h).sheafPushforwardContinuous AddCommGrpCat.{w}
          T.smallEtaleTopology S.smallEtaleTopology :=
  Functor.fullyFaithfulCancelRight
    (sheafToPresheaf T.smallEtaleTopology AddCommGrpCat.{w}) (Iso.refl _)


section Torsion

variable {X : Scheme.{u}} {Λ : Type v} [Ring Λ]
variable [HasSheafify X.smallEtaleTopology (ModuleCat.{w} Λ)]
variable [∀ U : X.Etale,
  HasWeakSheafify (X.smallEtaleTopology.over U) (ModuleCat.{w} Λ)]
variable [HasDerivedCategory (Sheaf X.smallEtaleTopology (ModuleCat.{w} Λ))]
variable [X.smallEtaleTopology.HasSheafCompose
  (forget₂ (ModuleCat.{w} Λ) AddCommGrpCat.{w})]

/-- An object of `D(X_étale, Λ)` has torsion cohomology sheaves when each
homology sheaf is locally torsion after forgetting from `Λ`-modules to abelian
groups. -/
def etaleDerivedIsTorsion (K : DerivedCategory (Sheaf X.smallEtaleTopology (ModuleCat.{w} Λ))) : Prop :=
  ∀ n : ℤ,
    IsLocallyTorsion
      ((sheafCompose X.smallEtaleTopology
          (forget₂ (ModuleCat.{w} Λ) AddCommGrpCat.{w})).obj
        ((DerivedCategory.homologyFunctor
            (Sheaf X.smallEtaleTopology (ModuleCat.{w} Λ)) n).obj K))

/-- Torsion cohomology sheaves are detected degreewise after forgetting to
abelian étale sheaves. -/
theorem etaleDerivedIsTorsion_iff (K : DerivedCategory (Sheaf X.smallEtaleTopology (ModuleCat.{w} Λ))) :
    etaleDerivedIsTorsion K ↔
      ∀ n : ℤ,
        IsLocallyTorsion
          ((sheafCompose X.smallEtaleTopology
              (forget₂ (ModuleCat.{w} Λ) AddCommGrpCat.{w})).obj
            ((DerivedCategory.homologyFunctor
                (Sheaf X.smallEtaleTopology (ModuleCat.{w} Λ)) n).obj K)) := Iff.rfl

end Torsion

section DerivedPushforward

variable {X Y : Scheme.{u}} (f : X ⟶ Y) {Λ : Type v} [Ring Λ]
variable [HasSheafify X.smallEtaleTopology (ModuleCat.{w} Λ)]
variable [∀ U : X.Etale,
  HasWeakSheafify (X.smallEtaleTopology.over U) (ModuleCat.{w} Λ)]
variable [HasDerivedCategory (Sheaf X.smallEtaleTopology (ModuleCat.{w} Λ))]
variable [HasSheafify Y.smallEtaleTopology (ModuleCat.{w} Λ)]
variable [∀ U : Y.Etale,
  HasWeakSheafify (Y.smallEtaleTopology.over U) (ModuleCat.{w} Λ)]
variable [HasDerivedCategory (Sheaf Y.smallEtaleTopology (ModuleCat.{w} Λ))]

/-- Derived small-étale pushforward `Rf_*` of sheaves of `Λ`-modules. -/
def etaleDerivedPushforward
    [((smallEtalePullback f).sheafPushforwardContinuous
        (ModuleCat.{w} Λ) Y.smallEtaleTopology X.smallEtaleTopology).Additive]
    [HasRightDerivedFunctor
      (RightDerived.Cochain.toDerived
        ((smallEtalePullback f).sheafPushforwardContinuous
          (ModuleCat.{w} Λ) Y.smallEtaleTopology X.smallEtaleTopology))
      (HomologicalComplex.quasiIso
        (Sheaf X.smallEtaleTopology (ModuleCat.{w} Λ)) (ComplexShape.up ℤ))] :
    DerivedCategory (Sheaf X.smallEtaleTopology (ModuleCat.{w} Λ)) ⥤ DerivedCategory (Sheaf Y.smallEtaleTopology (ModuleCat.{w} Λ)) :=
  RightDerived.Cochain.functor
    ((smallEtalePullback f).sheafPushforwardContinuous
      (ModuleCat.{w} Λ) Y.smallEtaleTopology X.smallEtaleTopology)

/-- Derived étale pushforward is the cochain-level total right derived functor of
continuous small-étale module pushforward. -/
theorem etaleDerivedPushforward_def
    [((smallEtalePullback f).sheafPushforwardContinuous
        (ModuleCat.{w} Λ) Y.smallEtaleTopology X.smallEtaleTopology).Additive]
    [HasRightDerivedFunctor
      (RightDerived.Cochain.toDerived
        ((smallEtalePullback f).sheafPushforwardContinuous
          (ModuleCat.{w} Λ) Y.smallEtaleTopology X.smallEtaleTopology))
      (HomologicalComplex.quasiIso
        (Sheaf X.smallEtaleTopology (ModuleCat.{w} Λ)) (ComplexShape.up ℤ))] :
    etaleDerivedPushforward f =
      RightDerived.Cochain.functor
        ((smallEtalePullback f).sheafPushforwardContinuous
          (ModuleCat.{w} Λ) Y.smallEtaleTopology X.smallEtaleTopology) := rfl

end DerivedPushforward

section DerivedGamma

variable (X : Scheme.{u}) (Λ : Type v) [Ring Λ]
variable [HasSheafify X.smallEtaleTopology (ModuleCat.{w} Λ)]
variable [∀ U : X.Etale,
  HasWeakSheafify (X.smallEtaleTopology.over U) (ModuleCat.{w} Λ)]
variable [HasDerivedCategory (Sheaf X.smallEtaleTopology (ModuleCat.{w} Λ))]
variable [HasDerivedCategory (ModuleCat.{w} Λ)]
variable [((sheafSections X.smallEtaleTopology (ModuleCat.{w} Λ)).obj
    (op (globalEtale X))).Additive]
variable [HasRightDerivedFunctor
  (RightDerived.Cochain.toDerived
    ((sheafSections X.smallEtaleTopology (ModuleCat.{w} Λ)).obj
      (op (globalEtale X))))
  (HomologicalComplex.quasiIso
    (Sheaf X.smallEtaleTopology (ModuleCat.{w} Λ)) (ComplexShape.up ℤ))]

/-- Derived global sections `RΓ(X, -)` on `D(X_étale, Λ)`, obtained as the
total right derived functor of small-étale module sections at `globalEtale X`. -/
def etaleDerivedGamma :
    DerivedCategory (Sheaf X.smallEtaleTopology (ModuleCat.{w} Λ)) ⥤ DerivedCategory (ModuleCat.{w} Λ) :=
  RightDerived.Cochain.functor
    ((sheafSections X.smallEtaleTopology (ModuleCat.{w} Λ)).obj
      (op (globalEtale X)))

/-- `RΓ(X, -)` is the cochain-level total right derived functor of sections at
the terminal object of `X_étale`. -/
theorem etaleDerivedGamma_def :
    etaleDerivedGamma X Λ =
      RightDerived.Cochain.functor
        ((sheafSections X.smallEtaleTopology (ModuleCat.{w} Λ)).obj
          (op (globalEtale X))) := rfl

end DerivedGamma

namespace Derived

section Admissible

variable (X : Scheme.{u}) (Λ : Type v) [Ring Λ]
variable [HasSheafify X.smallEtaleTopology (ModuleCat.{w} Λ)]
variable [∀ U : X.Etale,
  HasWeakSheafify (X.smallEtaleTopology.over U) (ModuleCat.{w} Λ)]
variable [HasDerivedCategory (Sheaf X.smallEtaleTopology (ModuleCat.{w} Λ))]
variable [X.smallEtaleTopology.HasSheafCompose
  (forget₂ (ModuleCat.{w} Λ) AddCommGrpCat.{w})]

/-- The objects with bounded-below torsion cohomology, together with all objects
when the coefficient ring is additively torsion. -/
def compactSupportAdmissible :
    ObjectProperty (DerivedCategory (Sheaf X.smallEtaleTopology (ModuleCat.{w} Λ))) :=
  fun K ↦ (etaleDerivedIsTorsion K ∧ ∃ n : ℤ, K.IsGE n) ∨ AddMonoid.IsTorsion Λ

/-- An object is admissible exactly when it has bounded-below torsion cohomology
or the coefficient ring is additively torsion. -/
theorem compactSupportAdmissible_iff
    (K : DerivedCategory (Sheaf X.smallEtaleTopology (ModuleCat.{w} Λ))) :
    compactSupportAdmissible X Λ K ↔
      (etaleDerivedIsTorsion K ∧ ∃ n : ℤ, K.IsGE n) ∨ AddMonoid.IsTorsion Λ := Iff.rfl

end Admissible

end Derived

/-- The constructed K-injective model supplies cochain right derivability for
this actual continuous pushforward. The Grothendieck structure is explicit. -/
instance etaleModulePushforward_hasRightDerived
    {X Y : Scheme.{u}} (f : X ⟶ Y) (Λ : Type v) [Ring Λ]
    [HasSheafify X.smallEtaleTopology (ModuleCat.{w} Λ)]
    [HasSheafify Y.smallEtaleTopology (ModuleCat.{w} Λ)]
    [∀ U : X.Etale,
      HasWeakSheafify (X.smallEtaleTopology.over U) (ModuleCat.{w} Λ)]
    [∀ U : Y.Etale,
      HasWeakSheafify (Y.smallEtaleTopology.over U) (ModuleCat.{w} Λ)]
    [HasDerivedCategory (Sheaf X.smallEtaleTopology (ModuleCat.{w} Λ))]
    [HasDerivedCategory (Sheaf Y.smallEtaleTopology (ModuleCat.{w} Λ))]
    [IsGrothendieckAbelian.{z} (Sheaf X.smallEtaleTopology (ModuleCat.{w} Λ))] :
    HasRightDerivedFunctor
      (RightDerived.Cochain.toDerived (etaleModulePushforward.{u, v, w} f Λ))
      (HomologicalComplex.quasiIso
        (Sheaf X.smallEtaleTopology (ModuleCat.{w} Λ)) (ComplexShape.up ℤ)) :=
  KInjectiveModel.hasRightDerived (etaleModulePushforward.{u, v, w} f Λ)

end AlgebraicGeometry.Scheme.Etale.Universe

end

noncomputable section

namespace AlgebraicGeometry.Scheme.Etale

/-- The same-universe continuous pushforward has the specified K-injective
model without an unresolved Grothendieck universe in instance search. -/
instance (priority := 1100) etaleContinuousPushforward_hasRightDerived
    {X Y : Scheme.{u}} (f : X ⟶ Y) (Λ : Type u) [Ring Λ]
    [HasSheafify X.smallEtaleTopology (ModuleCat.{u} Λ)]
    [HasSheafify Y.smallEtaleTopology (ModuleCat.{u} Λ)]
    [∀ U : X.Etale,
      HasWeakSheafify (X.smallEtaleTopology.over U) (ModuleCat.{u} Λ)]
    [∀ U : Y.Etale,
      HasWeakSheafify (Y.smallEtaleTopology.over U) (ModuleCat.{u} Λ)]
    [HasDerivedCategory (Sheaf X.smallEtaleTopology (ModuleCat.{u} Λ))]
    [HasDerivedCategory (Sheaf Y.smallEtaleTopology (ModuleCat.{u} Λ))] :
    HasRightDerivedFunctor
      (RightDerived.Cochain.toDerived
        ((smallEtalePullback f).sheafPushforwardContinuous
          (ModuleCat.{u} Λ) Y.smallEtaleTopology X.smallEtaleTopology))
      (HomologicalComplex.quasiIso
        (Sheaf X.smallEtaleTopology (ModuleCat.{u} Λ)) (ComplexShape.up ℤ)) := by
  letI : IsGrothendieckAbelian.{u}
      (Sheaf X.smallEtaleTopology (ModuleCat.{u} Λ)) :=
    Scheme.isGrothendieckAbelian_sheaf_smallEtaleTopology X (ModuleCat.{u} Λ)
  exact KInjectiveModel.hasRightDerived
    ((smallEtalePullback f).sheafPushforwardContinuous
      (ModuleCat.{u} Λ) Y.smallEtaleTopology X.smallEtaleTopology)

end AlgebraicGeometry.Scheme.Etale

end
