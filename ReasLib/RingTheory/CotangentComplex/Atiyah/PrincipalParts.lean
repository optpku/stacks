module

public import Mathlib.Algebra.Category.ModuleCat.Monoidal.Adjunction
public import Mathlib.Algebra.Homology.Embedding.Extend
public import Mathlib.Algebra.Category.ModuleCat.Differentials.Basic
public import Mathlib.Algebra.Homology.ShortComplex.Basic
public import Mathlib.Algebra.Homology.ShortComplex.ShortExact
public import Mathlib.Algebra.Homology.Single
public import Mathlib.AlgebraicTopology.AlternatingFaceMapComplex
public import Mathlib.Algebra.Category.ModuleCat.Presheaf
public import Mathlib.Algebra.Category.ModuleCat.Presheaf.Abelian
public import Mathlib.Algebra.Category.ModuleCat.Presheaf.EpiMono
public import ReasLib.Algebra.Module.PrincipalParts.RingHom.BaseChange
public import ReasLib.Algebra.Module.PrincipalParts.RingHom.FirstOrder
public import ReasLib.RingTheory.CotangentComplex.Basic

/-!
# First principal parts of a module on the polynomial site

For an `A`-algebra `B` and a `B`-module `M`, this module constructs the simplicial `P_•`-module
`P¹_{P_n/A}(restrictScalars (augmentationHom n) M)`, the first principal-parts sequence of
those `P_n`-modules, the underived degreewise extension-of-scalars functor along
`P_n → B` (to be left-derived), and the evaluation complexes of the flat
cotangent tensor and of the constant module `M`.
-/

@[expose] public section

open CategoryTheory
open CategoryTheory.Limits
open CategoryTheory.MonoidalCategory
open Functor.LaxMonoidal
open Opposite
open AlgebraicTopology
open HomologicalComplex
open ComplexShape
open scoped Simplicial
open scoped TensorProduct ChangeOfRings


noncomputable section

universe u

namespace Algebra.CotangentComplex.Atiyah

open scoped ModuleCat.Algebra

variable (A B : Type u) [CommRing A] [CommRing B] [Algebra A B]

/-- The object of `Under (CommRingCat.of A)` associated to an `A`-algebra `B`. -/
abbrev under : Under (CommRingCat.of A) :=
  Under.mk (CommRingCat.ofHom (algebraMap A B))

/-- The degree-`n` standard polynomial resolution term of `B` over `A`. -/
abbrev standardTerm (n : SimplexCategoryᵒᵖ) : Under (CommRingCat.of A) :=
  CommRingCat.Under.CotangentComplex.standardTerm (CommRingCat.of A) (under A B) n

/-- The structure map `A →+* P_n` of a standard-resolution term. -/
abbrev structureHom (n : SimplexCategoryᵒᵖ) : A →+* (standardTerm A B n).right :=
  (standardTerm A B n).hom.hom

/-- The augmentation `P_n →+* B` of a standard-resolution term. -/
abbrev augmentationHom (n : SimplexCategoryᵒᵖ) : (standardTerm A B n).right →+* B :=
  (CommRingCat.Under.CotangentComplex.standardAugmentation
    (CommRingCat.of A) (under A B) n).hom

/-- The ring map of standard-resolution terms induced by a simplex operator. -/
@[irreducible] def termMapHom {n m : SimplexCategoryᵒᵖ} (φ : n ⟶ m) :
    (standardTerm A B n).right →+* (standardTerm A B m).right :=
  (CommRingCat.Under.CotangentComplex.standardMap (CommRingCat.of A) (under A B) φ).right.hom

/-- Restriction of a `B`-module along the standard-resolution augmentation `P_n → B`. -/
abbrev restrictModule (M : ModuleCat.{u} B) (n : SimplexCategoryᵒᵖ) :
    ModuleCat.{u} (standardTerm A B n).right :=
  (ModuleCat.restrictScalars (augmentationHom A B n)).obj M

/-- The structure maps `A → P_n → P_m` and `A → P_m` agree. -/
theorem termMapHom_comp_structureHom {n m : SimplexCategoryᵒᵖ} (φ : n ⟶ m) :
    (termMapHom A B φ).comp (structureHom A B n) = structureHom A B m :=
  by
    unfold termMapHom structureHom
    exact congrArg (fun f => f.hom)
      (CommRingCat.Under.CotangentComplex.standardMap (CommRingCat.of A) (under A B) φ).w

/-- Restriction of `M` along `P → Q → B` compared with restriction along `P → B`. -/
def restrictModuleComp {P Q : Type u} [CommRing P] [CommRing Q]
    (b : P →+* Q) (τ : P →+* B) (τ' : Q →+* B)
    (hτ : τ = τ'.comp b) (M : ModuleCat.{u} B) :
    (ModuleCat.restrictScalars τ).obj M ⟶
      (ModuleCat.restrictScalars b).obj ((ModuleCat.restrictScalars τ').obj M) :=
  (ModuleCat.restrictScalarsComp' b τ' τ hτ).hom.app M

/-- The standard polynomial resolution as a simplicial commutative ring. -/
def standardSimplicialCommRing : SimplexCategoryᵒᵖ ⥤ CommRingCat.{u} := by
  refine {
    obj n := (standardTerm A B n).right
    map φ :=
      (CommRingCat.Under.CotangentComplex.standardMap (CommRingCat.of A) (under A B) φ).right
    map_id _ := ?_
    map_comp φ ψ := ?_
  }
  · change
      ((CommRingCat.Under.CotangentComplex.standardMap (CommRingCat.of A) (under A B)
        (𝟙 _)).right) = 𝟙 _
    simpa [CommRingCat.Under.CotangentComplex.standardMap] using congrArg (fun f => f.right)
      (((CommRingCat.Under.PolynomialResolution.evaluation (CommRingCat.of A)).obj (under A B)).left.map_id _)
  ·
    change
      ((CommRingCat.Under.CotangentComplex.standardMap (CommRingCat.of A) (under A B)
        (φ ≫ ψ)).right) =
        (CommRingCat.Under.CotangentComplex.standardMap (CommRingCat.of A) (under A B) φ).right ≫
          (CommRingCat.Under.CotangentComplex.standardMap (CommRingCat.of A) (under A B) ψ).right
    simpa [CommRingCat.Under.CotangentComplex.standardMap] using congrArg (fun f => f.right)
      (((CommRingCat.Under.PolynomialResolution.evaluation (CommRingCat.of A)).obj (under A B)).left.map_comp φ ψ)

/-- The standard polynomial resolution as a simplicial ring. -/
def standardSimplicialRing : SimplexCategoryᵒᵖ ⥤ RingCat.{u} := by
  refine {
    obj n := RingCat.of (standardTerm A B n).right
    map φ := RingCat.ofHom (termMapHom A B φ)
    map_id _ := ?_
    map_comp φ ψ := ?_
  }
  · change RingCat.ofHom (termMapHom A B (𝟙 _)) = 𝟙 _
    apply RingCat.hom_ext
    simpa [termMapHom, CommRingCat.Under.CotangentComplex.standardMap] using congrArg
      (fun f => f.right.hom)
      (((CommRingCat.Under.PolynomialResolution.evaluation (CommRingCat.of A)).obj (under A B)).left.map_id _)
  ·
    change RingCat.ofHom (termMapHom A B (φ ≫ ψ)) =
      RingCat.ofHom (termMapHom A B φ) ≫ RingCat.ofHom (termMapHom A B ψ)
    apply RingCat.hom_ext
    simpa [termMapHom, CommRingCat.Under.CotangentComplex.standardMap] using congrArg
      (fun f => f.right.hom)
      (((CommRingCat.Under.PolynomialResolution.evaluation (CommRingCat.of A)).obj (under A B)).left.map_comp φ ψ)

/-- Unfolding of `standardSimplicialRing` on objects as the underlying ring of a standard term. -/
theorem standardSimplicialRing_obj (n : SimplexCategoryᵒᵖ) :
    (standardSimplicialRing A B).obj n = RingCat.of (standardTerm A B n).right :=
  rfl

/-- The underlying type of a standard simplicial ring object is a commutative ring. -/
instance standardSimplicialRing_commRing (n : SimplexCategoryᵒᵖ) :
    CommRing ((standardSimplicialRing A B).obj n : Type u) :=
  inferInstanceAs (CommRing (standardTerm A B n).right)

/-- The constant simplicial commutative ring on `B`. -/
def constantSimplicialCommRing : SimplexCategoryᵒᵖ ⥤ CommRingCat.{u} :=
  (Functor.const _).obj (under A B).right

/-- The constant simplicial ring on `B`. -/
def constantSimplicialRing : SimplexCategoryᵒᵖ ⥤ RingCat.{u} := by
  refine {
    obj _ := RingCat.of (under A B).right
    map _ := RingCat.ofHom (RingHom.id B)
    map_id _ := ?_
    map_comp _ _ := ?_
  }
  all_goals rfl

/-- Unfolding of `constantSimplicialRing` on objects as the underlying ring of `B`. -/
theorem constantSimplicialRing_obj (n : SimplexCategoryᵒᵖ) :
    (constantSimplicialRing A B).obj n = RingCat.of (under A B).right :=
  rfl

/-- The augmentation `P_• ⟶ B` as a map of simplicial commutative rings. -/
def augmentationCommRing :
    standardSimplicialCommRing A B ⟶ constantSimplicialCommRing A B where
  app n :=
    CommRingCat.Under.CotangentComplex.standardAugmentation
      (CommRingCat.of A) (under A B) n
  naturality _ _ φ := by
    change
      (CommRingCat.Under.CotangentComplex.standardMap (CommRingCat.of A) (under A B) φ).right ≫
          CommRingCat.Under.CotangentComplex.standardAugmentation
            (CommRingCat.of A) (under A B) _ =
        CommRingCat.Under.CotangentComplex.standardAugmentation
          (CommRingCat.of A) (under A B) _
    exact congrArg (fun f => f.right)
      (((CommRingCat.Under.PolynomialResolution.evaluation (CommRingCat.of A)).obj (under A B)).hom.naturality φ)

/-- The augmentation `P_• ⟶ B` as a map of simplicial rings. -/
def augmentation : standardSimplicialRing A B ⟶ constantSimplicialRing A B where
  app n := RingCat.ofHom (augmentationHom A B n)
  naturality _ _ φ := by
    apply RingCat.hom_ext
    change (augmentationHom A B _).comp (termMapHom A B φ) = augmentationHom A B _
    unfold termMapHom augmentationHom
    exact congrArg (fun f => f.right.hom)
      (((CommRingCat.Under.PolynomialResolution.evaluation (CommRingCat.of A)).obj (under A B)).hom.naturality φ)

/-- A component of `augmentation` is the standard-resolution augmentation in that degree. -/
theorem augmentation_app (n : SimplexCategoryᵒᵖ) :
    (augmentation A B).app n = RingCat.ofHom (augmentationHom A B n) :=
  rfl

set_option backward.defeqAttrib.useBackward true in
/-- The augmentation commutes with a map between standard-resolution terms. -/
theorem augmentationHom_comp_termMapHom {n m : SimplexCategoryᵒᵖ} (φ : n ⟶ m) :
    augmentationHom A B n = (augmentationHom A B m).comp (termMapHom A B φ) := by
  exact (congrArg RingCat.Hom.hom ((augmentation A B).naturality φ)).symm

/-- The simplicial `P_•`-module obtained by restricting `M` along `P_n → B`. -/
def restrictedModule (M : ModuleCat.{u} B) :
    PresheafOfModules.{u} (standardSimplicialRing A B) := by
  refine {
    obj n := restrictModule A B M n
    map {n m} φ :=
      restrictModuleComp B (termMapHom A B φ) (augmentationHom A B n)
        (augmentationHom A B m) (by
          unfold termMapHom augmentationHom standardTerm under
          exact CommRingCat.Under.CotangentComplex.standardMap_comp_augmentation_hom
            (CommRingCat.of A) (Under.mk (CommRingCat.ofHom (algebraMap A B))) φ) M
    map_id _ := ?_
    map_comp _ _ := ?_
  }
  all_goals
    apply ModuleCat.hom_ext
    rfl

/-- Degreewise, `restrictedModule` is restriction of scalars of `M` along the augmentation. -/
theorem restrictedModule_obj (M : ModuleCat.{u} B) (n : SimplexCategoryᵒᵖ) :
    (restrictedModule A B M).obj n = restrictModule A B M n :=
  rfl

/-- A simplicial operator of the standard resolution commutes with the structure maps. -/
theorem termMapHom_comp_structureHom_under {n m : SimplexCategoryᵒᵖ} (φ : n ⟶ m) :
    (standardTerm A B n).hom ≫ CommRingCat.ofHom (termMapHom A B φ) =
      (standardTerm A B m).hom :=
  by
    unfold termMapHom
    exact (CommRingCat.Under.CotangentComplex.standardMap
      (CommRingCat.of A) (under A B) φ).w

/-- The comparison from a `P`-tensor of restrictions to the restriction of a `Q`-tensor. -/
def restrictCotangentTensor {P Q : Type u} [CommRing P] [CommRing Q]
    (b : P →+* Q) (f : CommRingCat.of A ⟶ CommRingCat.of Q) (N : ModuleCat.{u} Q) :
    (ModuleCat.restrictScalars b).obj (CommRingCat.KaehlerDifferential f) ⊗
        (ModuleCat.restrictScalars b).obj N ⟶
      (ModuleCat.restrictScalars b).obj (CommRingCat.KaehlerDifferential f ⊗ N) :=
  μ (ModuleCat.restrictScalars b) (CommRingCat.KaehlerDifferential f) N

/-- Restriction of first-order cotangent tensors along a simplex operator. -/
def cotangentRestrictHom (M : ModuleCat.{u} B) {n m : SimplexCategoryᵒᵖ} (φ : n ⟶ m) :
    PrincipalParts.RingHom.FirstOrder.cotangent (structureHom A B n)
        (restrictModule A B M n) ⟶
      (ModuleCat.restrictScalars ((standardSimplicialRing A B).map φ).hom).obj
        (PrincipalParts.RingHom.FirstOrder.cotangent (structureHom A B m)
          (restrictModule A B M m)) :=
  tensorHom (by
      unfold termMapHom
      exact CommRingCat.Under.CotangentComplex.simplicialDifferentialsMap
        (CommRingCat.of A) (under A B) φ :
      CommRingCat.KaehlerDifferential (standardTerm A B n).hom ⟶
        (ModuleCat.restrictScalars (termMapHom A B φ)).obj
          (CommRingCat.KaehlerDifferential (standardTerm A B m).hom))
      (restrictModuleComp B (termMapHom A B φ) (augmentationHom A B n)
        (augmentationHom A B m) (by
          unfold termMapHom augmentationHom standardTerm under
          exact CommRingCat.Under.CotangentComplex.standardMap_comp_augmentation_hom
            (CommRingCat.of A) (Under.mk (CommRingCat.ofHom (algebraMap A B))) φ) M) ≫
    μ (ModuleCat.restrictScalars (termMapHom A B φ))
      (CommRingCat.KaehlerDifferential (standardTerm A B m).hom)
      (restrictModule A B M m)

set_option backward.defeqAttrib.useBackward true in
/-- A map out of a cotangent tensor is determined on `d s ⊗ m`. -/
theorem cotangentTensor_hom_ext {P : Type u} [CommRing P] (σ : A →+* P)
    (M : ModuleCat.{u} P) {N : ModuleCat.{u} P}
    {f g : PrincipalParts.RingHom.FirstOrder.cotangent σ M ⟶ N}
    (h : ∀ (s : P) (m : M),
      f (CommRingCat.KaehlerDifferential.d (f := CommRingCat.ofHom σ) s ⊗ₜ[P] m) =
        g (CommRingCat.KaehlerDifferential.d (f := CommRingCat.ofHom σ) s ⊗ₜ[P] m)) :
    f = g := by
  letI : Algebra A P := σ.toAlgebra
  apply ModuleCat.hom_ext
  apply TensorProduct.curry_injective
  apply Derivation.liftKaehlerDifferential_unique
  ext s m
  exact h s m

set_option backward.defeqAttrib.useBackward true in
set_option backward.isDefEq.respectTransparency false in
/-- The restriction map on cotangent tensors sends `d s ⊗ m` to `d (φ s) ⊗ m`. -/
theorem cotangentRestrictHom_D_tmul (M : ModuleCat.{u} B) {n m : SimplexCategoryᵒᵖ}
    (φ : n ⟶ m) (s : (standardTerm A B n).right) (x : restrictModule A B M n) :
    cotangentRestrictHom A B M φ
        (CommRingCat.KaehlerDifferential.d (f := (standardTerm A B n).hom) s ⊗ₜ[_] x) =
      CommRingCat.KaehlerDifferential.d (f := (standardTerm A B m).hom)
          (termMapHom A B φ s) ⊗ₜ[(standardTerm A B m).right]
            (show restrictModule A B M m from x) := by
  change μ (ModuleCat.restrictScalars (termMapHom A B φ))
      (CommRingCat.KaehlerDifferential (standardTerm A B m).hom) (restrictModule A B M m)
      ((CommRingCat.Under.CotangentComplex.simplicialDifferentialsMap
        (CommRingCat.of A) (under A B) φ
        (CommRingCat.KaehlerDifferential.d (f := (standardTerm A B n).hom) s)) ⊗ₜ[_]
          (show (ModuleCat.restrictScalars (termMapHom A B φ)).obj
            (restrictModule A B M m) from x)) = _
  rw [ModuleCat.restrictScalars_μ_tmul]
  change (CommRingCat.Under.CotangentComplex.simplicialDifferentialsMap
      (CommRingCat.of A) (under A B) φ
      (CommRingCat.KaehlerDifferential.d (f := (standardTerm A B n).hom) s)) ⊗ₜ[_]
        (show restrictModule A B M m from x) = _
  rw [CommRingCat.Under.CotangentComplex.simplicialDifferentialsMap,
    CommRingCat.KaehlerDifferential.map_d]
  simp only [termMapHom]

set_option backward.defeqAttrib.useBackward true in
set_option backward.isDefEq.respectTransparency false in
/-- The simplicial `P_•`-module `Ω_{P_n/A} ⊗_{P_n} M`. -/
def cotangentModule (M : ModuleCat.{u} B) :
    PresheafOfModules.{u} (standardSimplicialRing A B) := by
  refine {
    obj n :=
      PrincipalParts.RingHom.FirstOrder.cotangent (structureHom A B n)
        (restrictModule A B M n)
    map φ := cotangentRestrictHom A B M φ
    map_id _ := ?_
    map_comp _ _ := ?_
  }
  · rename_i n
    apply cotangentTensor_hom_ext A (P := (standardTerm A B n).right) (structureHom A B n) (restrictModule A B M n)
    intro s x
    change cotangentRestrictHom A B M (𝟙 n)
        (CommRingCat.KaehlerDifferential.d (f := (standardTerm A B n).hom) s ⊗ₜ[(standardTerm A B n).right] x) =
      CommRingCat.KaehlerDifferential.d (f := (standardTerm A B n).hom) s ⊗ₜ[(standardTerm A B n).right] x
    erw [cotangentRestrictHom_D_tmul A B M (𝟙 n) s x]
    have h := congrArg RingCat.Hom.hom ((standardSimplicialRing A B).map_id n)
    change termMapHom A B (𝟙 n) = RingHom.id _ at h
    rw [h]
    rfl
  · rename_i n m k φ ψ
    apply cotangentTensor_hom_ext A (P := (standardTerm A B n).right) (structureHom A B n) (restrictModule A B M n)
    intro s x
    change cotangentRestrictHom A B M (φ ≫ ψ)
        (CommRingCat.KaehlerDifferential.d (f := (standardTerm A B n).hom) s ⊗ₜ[(standardTerm A B n).right] x) =
      cotangentRestrictHom A B M ψ (cotangentRestrictHom A B M φ
        (CommRingCat.KaehlerDifferential.d (f := (standardTerm A B n).hom) s ⊗ₜ[(standardTerm A B n).right] x))
    erw [cotangentRestrictHom_D_tmul A B M (φ ≫ ψ) s x,
      cotangentRestrictHom_D_tmul A B M φ s x,
      cotangentRestrictHom_D_tmul A B M ψ (termMapHom A B φ s)
        (show restrictModule A B M m from x)]
    have h := congrArg RingCat.Hom.hom ((standardSimplicialRing A B).map_comp φ ψ)
    change termMapHom A B (φ ≫ ψ) = (termMapHom A B ψ).comp (termMapHom A B φ) at h
    rw [h]
    rfl

/-- Degreewise, `cotangentModule` is the Kähler tensor of the restricted module. -/
theorem cotangentModule_obj (M : ModuleCat.{u} B) (n : SimplexCategoryᵒᵖ) :
    (cotangentModule A B M).obj n =
      PrincipalParts.RingHom.FirstOrder.cotangent (structureHom A B n)
        (restrictModule A B M n) :=
  rfl

/-- Base change of first principal parts along an explicit commuting square. -/
def principalPartsRestrictMap {P Q : Type u} [CommRing P] [CommRing Q]
    (σ : A →+* P) (σ' : A →+* Q) (τ : P →+* B) (τ' : Q →+* B) (b : P →+* Q)
    (hσ : b.comp σ = σ') (hτ : τ = τ'.comp b) (M : ModuleCat.{u} B) :
    PrincipalParts.RingHom.module σ ((ModuleCat.restrictScalars τ).obj M) 1 ⟶
      (ModuleCat.restrictScalars b).obj
        (PrincipalParts.RingHom.module σ' ((ModuleCat.restrictScalars τ').obj M) 1) :=
  PrincipalParts.RingHom.BaseChange.map σ σ' (RingHom.id A) b
    (hσ.trans (RingHom.comp_id σ').symm) 1 (restrictModuleComp B b τ τ' hτ M)

set_option backward.defeqAttrib.useBackward true in
/-- A map out of first principal parts is determined on universal classes. -/
theorem principalParts_hom_ext {P : Type u} [CommRing P] (σ : A →+* P)
    (M : ModuleCat.{u} P) {N : ModuleCat.{u} P}
    {f g : PrincipalParts.RingHom.module σ M 1 ⟶ N}
    (h : ∀ m : M, f (PrincipalParts.RingHom.universalClass σ M 1 m) =
      g (PrincipalParts.RingHom.universalClass σ M 1 m)) : f = g := by
  letI : Algebra A P := PrincipalParts.RingHom.algebra σ
  letI : Module A M := PrincipalParts.RingHom.sourceModule σ M
  letI : IsScalarTower A P M := IsScalarTower.of_compHom A P M
  letI : Module A N := PrincipalParts.RingHom.sourceModule σ N
  letI : IsScalarTower A P N := IsScalarTower.of_compHom A P N
  apply ModuleCat.hom_ext
  exact PrincipalParts.linearMap_ext 1 h

set_option backward.defeqAttrib.useBackward true in
set_option backward.isDefEq.respectTransparency false in
omit [Algebra A B] in
/-- Restriction of principal parts preserves the universal class of a section. -/
theorem principalPartsRestrictMap_universalClass {P Q : Type u} [CommRing P] [CommRing Q]
    (σ : A →+* P) (σ' : A →+* Q) (τ : P →+* B) (τ' : Q →+* B) (b : P →+* Q)
    (hσ : b.comp σ = σ') (hτ : τ = τ'.comp b) (M : ModuleCat.{u} B) (x : M) :
    principalPartsRestrictMap A B σ σ' τ τ' b hσ hτ M
        (PrincipalParts.RingHom.universalClass σ ((ModuleCat.restrictScalars τ).obj M) 1 x) =
      PrincipalParts.RingHom.universalClass σ' ((ModuleCat.restrictScalars τ').obj M) 1 x := by
  -- The local actions are those selected by the explicit square in `RingHom.BaseChange.map`.
  letI : Algebra A P := PrincipalParts.RingHom.algebra σ
  letI : Algebra A A := PrincipalParts.RingHom.algebra (RingHom.id A)
  letI : Algebra P Q := PrincipalParts.RingHom.algebra b
  letI : Algebra A Q := PrincipalParts.RingHom.algebra σ'
  letI : Algebra A Q := PrincipalParts.RingHom.algebra (σ'.comp (RingHom.id A))
  letI : IsScalarTower A P Q :=
    IsScalarTower.of_algebraMap_eq' (hσ.trans (RingHom.comp_id σ').symm).symm
  letI : IsScalarTower A A Q := IsScalarTower.of_compHom A A Q
  letI : Module A ((ModuleCat.restrictScalars τ).obj M) :=
    PrincipalParts.RingHom.sourceModule σ _
  letI : IsScalarTower A P ((ModuleCat.restrictScalars τ).obj M) :=
    IsScalarTower.of_compHom A P _
  letI : Module A ((ModuleCat.restrictScalars τ').obj M) :=
    PrincipalParts.RingHom.sourceModule σ' _
  letI : Module P ((ModuleCat.restrictScalars τ').obj M) :=
    PrincipalParts.RingHom.sourceModule b _
  letI : Module A ((ModuleCat.restrictScalars τ').obj M) :=
    PrincipalParts.RingHom.sourceModule (σ'.comp (RingHom.id A)) _
  letI : IsScalarTower A Q ((ModuleCat.restrictScalars τ').obj M) :=
    IsScalarTower.of_compHom A Q _
  letI : IsScalarTower P Q ((ModuleCat.restrictScalars τ').obj M) :=
    IsScalarTower.of_compHom P Q _
  letI : IsScalarTower A A ((ModuleCat.restrictScalars τ').obj M) :=
    IsScalarTower.of_compHom A A _
  change PrincipalParts.BaseChange.map (A := A) (B := P) (A' := A) (B' := Q)
      (M := (ModuleCat.restrictScalars τ).obj M) (M' := (ModuleCat.restrictScalars τ').obj M)
      1 (restrictModuleComp B b τ τ' hτ M).hom
      (PrincipalParts.universalDifferential (R := A) (S := P)
        (M := (ModuleCat.restrictScalars τ).obj M) 1 x) =
    PrincipalParts.universalDifferential (R := A) (S := Q)
      (M := (ModuleCat.restrictScalars τ').obj M) 1 x
  rw [PrincipalParts.BaseChange.map_apply_universalDifferential]
  rfl

set_option backward.defeqAttrib.useBackward true in
set_option backward.isDefEq.respectTransparency false in
/-- The simplicial `P_•`-module `P¹_{P_n/A}(restrictScalars (augmentationHom n) M)`. -/
def principalPartsModule (M : ModuleCat.{u} B) :
    PresheafOfModules.{u} (standardSimplicialRing A B) := by
  refine {
    obj n :=
      PrincipalParts.RingHom.module (structureHom A B n) (restrictModule A B M n) 1
    map {n m} φ :=
      principalPartsRestrictMap A B (structureHom A B n) (structureHom A B m)
        (augmentationHom A B n) (augmentationHom A B m) (termMapHom A B φ)
        (termMapHom_comp_structureHom A B φ) (by
          unfold termMapHom augmentationHom standardTerm under
          exact CommRingCat.Under.CotangentComplex.standardMap_comp_augmentation_hom
            (CommRingCat.of A) (Under.mk (CommRingCat.ofHom (algebraMap A B))) φ) M
    map_id _ := ?_
    map_comp _ _ := ?_
  }
  · rename_i n
    apply principalParts_hom_ext A (P := (standardTerm A B n).right) (structureHom A B n) (restrictModule A B M n)
    intro x
    change principalPartsRestrictMap A B _ _ _ _ _ _ _ M
      (PrincipalParts.RingHom.universalClass _ _ 1 x) =
        PrincipalParts.RingHom.universalClass _ _ 1 x
    erw [principalPartsRestrictMap_universalClass]
  · rename_i n m k φ ψ
    apply principalParts_hom_ext A (P := (standardTerm A B n).right) (structureHom A B n) (restrictModule A B M n)
    intro x
    change principalPartsRestrictMap A B (structureHom A B n) (structureHom A B k)
        (augmentationHom A B n) (augmentationHom A B k) (termMapHom A B (φ ≫ ψ))
          (termMapHom_comp_structureHom A B (φ ≫ ψ))
          (augmentationHom_comp_termMapHom A B (φ ≫ ψ)) M
        (PrincipalParts.RingHom.universalClass (structureHom A B n) (restrictModule A B M n) 1 x) =
      principalPartsRestrictMap A B (structureHom A B m) (structureHom A B k)
        (augmentationHom A B m) (augmentationHom A B k) (termMapHom A B ψ) (termMapHom_comp_structureHom A B ψ)
          (augmentationHom_comp_termMapHom A B ψ) M
        (principalPartsRestrictMap A B (structureHom A B n) (structureHom A B m)
          (augmentationHom A B n) (augmentationHom A B m) (termMapHom A B φ) (termMapHom_comp_structureHom A B φ)
            (augmentationHom_comp_termMapHom A B φ) M
          (PrincipalParts.RingHom.universalClass (structureHom A B n) (restrictModule A B M n) 1 x))
    erw [principalPartsRestrictMap_universalClass, principalPartsRestrictMap_universalClass,
      principalPartsRestrictMap_universalClass]

/-- Degreewise, `principalPartsModule` is first principal parts of the restricted module. -/
theorem principalPartsModule_obj (M : ModuleCat.{u} B) (n : SimplexCategoryᵒᵖ) :
    (principalPartsModule A B M).obj n =
      PrincipalParts.RingHom.module (structureHom A B n) (restrictModule A B M n) 1 :=
  rfl

/-- The first-order cotangent arrow in degree `n`, as a map of `P_n`-modules. -/
def cotangentToDegree (M : ModuleCat.{u} B) (n : SimplexCategoryᵒᵖ) :
    (cotangentModule A B M).obj n ⟶ (principalPartsModule A B M).obj n :=
  PrincipalParts.RingHom.FirstOrder.cotangentTo (structureHom A B n)
    (restrictModule A B M n)

/-- The first-order projection in degree `n`, as a map of `P_n`-modules. -/
def projectionDegree (M : ModuleCat.{u} B) (n : SimplexCategoryᵒᵖ) :
    (principalPartsModule A B M).obj n ⟶ (restrictedModule A B M).obj n :=
  PrincipalParts.RingHom.FirstOrder.projection (structureHom A B n)
    (restrictModule A B M n)

set_option backward.defeqAttrib.useBackward true in
set_option backward.isDefEq.respectTransparency false in
/-- The degreewise cotangent arrow is the first-order scalar commutator. -/
theorem cotangentToDegree_D_tmul (M : ModuleCat.{u} B) (n : SimplexCategoryᵒᵖ)
    (s : (standardTerm A B n).right) (x : restrictModule A B M n) :
    PrincipalParts.RingHom.FirstOrder.cotangentTo (structureHom A B n) (restrictModule A B M n)
        (CommRingCat.KaehlerDifferential.d (f := (standardTerm A B n).hom) s ⊗ₜ[(standardTerm A B n).right] x) =
      PrincipalParts.RingHom.universalClass (structureHom A B n) (restrictModule A B M n) 1
          (s • x) -
        s • PrincipalParts.RingHom.universalClass (structureHom A B n)
          (restrictModule A B M n) 1 x := by
  letI : Algebra A (standardTerm A B n).right :=
    PrincipalParts.RingHom.algebra (structureHom A B n)
  letI : Module A (restrictModule A B M n) :=
    PrincipalParts.RingHom.sourceModule (structureHom A B n) (restrictModule A B M n)
  letI : IsScalarTower A (standardTerm A B n).right (restrictModule A B M n) :=
    IsScalarTower.of_compHom A (standardTerm A B n).right (restrictModule A B M n)
  exact PrincipalParts.FirstOrder.cotangentTo_D_tmul
    (R := A) (S := (standardTerm A B n).right) (M := restrictModule A B M n) s x

set_option backward.defeqAttrib.useBackward true in
set_option backward.isDefEq.respectTransparency false in
/-- The degreewise projection sends the universal class of a section back to it. -/
theorem projectionDegree_universalClass (M : ModuleCat.{u} B) (n : SimplexCategoryᵒᵖ)
    (x : restrictModule A B M n) :
    projectionDegree A B M n
      (PrincipalParts.RingHom.universalClass (structureHom A B n) (restrictModule A B M n) 1 x) =
        x := by
  letI : Algebra A (standardTerm A B n).right :=
    PrincipalParts.RingHom.algebra (structureHom A B n)
  letI : Module A (restrictModule A B M n) :=
    PrincipalParts.RingHom.sourceModule (structureHom A B n) (restrictModule A B M n)
  letI : IsScalarTower A (standardTerm A B n).right (restrictModule A B M n) :=
    IsScalarTower.of_compHom A (standardTerm A B n).right (restrictModule A B M n)
  exact PrincipalParts.FirstOrder.projection_apply_universalClass
    (R := A) (S := (standardTerm A B n).right) (M := restrictModule A B M n) x

set_option backward.defeqAttrib.useBackward true in
set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 800000 in
/-- The assembled cotangent arrow of the simplicial first principal-parts sequence. -/
def principalPartsSequence_f (M : ModuleCat.{u} B) :
    cotangentModule A B M ⟶ principalPartsModule A B M where
  app n := cotangentToDegree A B M n
  naturality := fun {n m} φ => by
    apply cotangentTensor_hom_ext A (P := (standardTerm A B n).right) (structureHom A B n) (restrictModule A B M n)
    intro s x
    change PrincipalParts.RingHom.FirstOrder.cotangentTo (structureHom A B m) (restrictModule A B M m)
        (cotangentRestrictHom A B M φ
          (CommRingCat.KaehlerDifferential.d (f := (standardTerm A B n).hom) s ⊗ₜ[(standardTerm A B n).right] x)) =
      principalPartsRestrictMap A B (structureHom A B n) (structureHom A B m)
        (augmentationHom A B n) (augmentationHom A B m) (termMapHom A B φ)
        (termMapHom_comp_structureHom A B φ) (augmentationHom_comp_termMapHom A B φ) M
        (PrincipalParts.RingHom.FirstOrder.cotangentTo (structureHom A B n) (restrictModule A B M n)
          (CommRingCat.KaehlerDifferential.d (f := (standardTerm A B n).hom) s ⊗ₜ[(standardTerm A B n).right] x))
    erw [cotangentRestrictHom_D_tmul A B M φ s x,
      cotangentToDegree_D_tmul A B M m (termMapHom A B φ s)
        (show restrictModule A B M m from x),
      cotangentToDegree_D_tmul A B M n s x,
      map_sub, map_smul, principalPartsRestrictMap_universalClass,
      principalPartsRestrictMap_universalClass]
    change PrincipalParts.RingHom.universalClass (structureHom A B m) (restrictModule A B M m) 1
        ((augmentationHom A B m) (termMapHom A B φ s) • (x : M)) -
        (termMapHom A B φ s) • PrincipalParts.RingHom.universalClass
          (structureHom A B m) (restrictModule A B M m) 1 x =
      PrincipalParts.RingHom.universalClass (structureHom A B m) (restrictModule A B M m) 1
        ((augmentationHom A B n) s • (x : M)) -
        (termMapHom A B φ s) • PrincipalParts.RingHom.universalClass
          (structureHom A B m) (restrictModule A B M m) 1 x
    have h := congrArg (fun τ : (standardTerm A B n).right →+* B => τ s)
      (augmentationHom_comp_termMapHom A B φ)
    change (augmentationHom A B n) s = (augmentationHom A B m) (termMapHom A B φ s) at h
    rw [h]

set_option backward.defeqAttrib.useBackward true in
set_option backward.isDefEq.respectTransparency false in
/-- The assembled projection of the simplicial first principal-parts sequence. -/
def principalPartsSequence_g (M : ModuleCat.{u} B) :
    principalPartsModule A B M ⟶ restrictedModule A B M where
  app n := projectionDegree A B M n
  naturality := fun {n m} φ => by
    apply principalParts_hom_ext A (P := (standardTerm A B n).right) (structureHom A B n) (restrictModule A B M n)
    intro x
    change projectionDegree A B M m
        (principalPartsRestrictMap A B (structureHom A B n) (structureHom A B m)
          (augmentationHom A B n) (augmentationHom A B m) (termMapHom A B φ)
          (termMapHom_comp_structureHom A B φ) (augmentationHom_comp_termMapHom A B φ) M
          (PrincipalParts.RingHom.universalClass _ _ 1 x)) =
      projectionDegree A B M n (PrincipalParts.RingHom.universalClass _ _ 1 x)
    erw [principalPartsRestrictMap_universalClass, projectionDegree_universalClass,
      projectionDegree_universalClass]

/-- The two assembled principal-parts arrows compose to zero. -/
theorem principalPartsSequence_zero (M : ModuleCat.{u} B) :
    principalPartsSequence_f A B M ≫ principalPartsSequence_g A B M = 0 :=
  by
    apply PresheafOfModules.hom_ext
    intro n
    change cotangentToDegree A B M n ≫ projectionDegree A B M n = 0
    exact PrincipalParts.RingHom.FirstOrder.zero (structureHom A B n)
      (restrictModule A B M n)

/-- The short complex of simplicial `P_•`-modules
`Ω_{P_•/A} ⊗ M ⟶ P¹_{P_•/A}(M) ⟶ M`. -/
def principalPartsSequence (M : ModuleCat.{u} B) :
    ShortComplex (PresheafOfModules.{u} (standardSimplicialRing A B)) :=
  ShortComplex.mk (principalPartsSequence_f A B M) (principalPartsSequence_g A B M)
    (principalPartsSequence_zero A B M)

/-- Unfolding of `principalPartsSequence` as a short complex with the assembled arrows. -/
theorem principalPartsSequence_eq (M : ModuleCat.{u} B) :
    principalPartsSequence A B M =
      ShortComplex.mk (principalPartsSequence_f A B M) (principalPartsSequence_g A B M)
        (principalPartsSequence_zero A B M) :=
  rfl

/-- The left term of `principalPartsSequence` is the assembled cotangent module. -/
theorem principalPartsSequence_X₁ (M : ModuleCat.{u} B) :
    (principalPartsSequence A B M).X₁ = cotangentModule A B M :=
  rfl

/-- The middle term of `principalPartsSequence` is the assembled first principal-parts module. -/
theorem principalPartsSequence_X₂ (M : ModuleCat.{u} B) :
    (principalPartsSequence A B M).X₂ = principalPartsModule A B M :=
  rfl

/-- The right term of `principalPartsSequence` is the assembled restriction of `M`. -/
theorem principalPartsSequence_X₃ (M : ModuleCat.{u} B) :
    (principalPartsSequence A B M).X₃ = restrictedModule A B M :=
  rfl

/-- The simplicial first principal-parts sequence is short exact. -/
theorem principalPartsSequence_shortExact (M : ModuleCat.{u} B) :
    (principalPartsSequence A B M).ShortExact :=
  by
    have hX (n : SimplexCategoryᵒᵖ) :
        ((principalPartsSequence A B M).map
          (PresheafOfModules.evaluation (standardSimplicialRing A B) n)).ShortExact :=
      PrincipalParts.RingHom.FirstOrder.shortExact (structureHom A B n)
        (restrictModule A B M n)
    refine { exact := ?_, mono_f := ?_, epi_g := ?_ }
    · apply ShortComplex.exact_of_f_is_kernel
      apply PresheafOfModules.evaluationJointlyReflectsLimits
      intro n
      exact (Limits.isLimitMapConeForkEquiv'
        (PresheafOfModules.evaluation (standardSimplicialRing A B) n)
        (principalPartsSequence A B M).zero).symm (hX n).fIsKernel
    · exact PresheafOfModules.mono_of_injective
        (fun {n} => (hX n).moduleCat_injective_f)
    · exact PresheafOfModules.epi_of_surjective
        (fun {n} => (hX n).moduleCat_surjective_g)

/-- Degreewise underived extension of scalars along the augmentations `P_n → B`. -/
def extensionMap (N : PresheafOfModules.{u} (standardSimplicialRing A B))
    {n m : SimplexCategoryᵒᵖ} (φ : n ⟶ m) :
    (ModuleCat.extendScalars (augmentationHom A B n)).obj (N.obj n) ⟶
      (ModuleCat.extendScalars (augmentationHom A B m)).obj (N.obj m) :=
  ((ModuleCat.extendRestrictScalarsAdj (augmentationHom A B n)).homEquiv _ _).symm
    (N.map φ ≫
      (ModuleCat.restrictScalars (termMapHom A B φ)).map
        ((ModuleCat.extendRestrictScalarsAdj (augmentationHom A B m)).unit.app (N.obj m)) ≫
      (ModuleCat.restrictScalarsComp' (termMapHom A B φ) (augmentationHom A B m)
        (augmentationHom A B n) (by
          unfold termMapHom augmentationHom standardTerm under
          exact CommRingCat.Under.CotangentComplex.standardMap_comp_augmentation_hom
            (CommRingCat.of A) (Under.mk (CommRingCat.ofHom (algebraMap A B))) φ)).inv.app _)

set_option backward.defeqAttrib.useBackward true in
set_option backward.isDefEq.respectTransparency false in
/-- Extension along a simplex operator sends `1 ⊗ x` to `1 ⊗ N.map φ x`. -/
theorem extensionMap_one_tmul (N : PresheafOfModules.{u} (standardSimplicialRing A B))
    {n m : SimplexCategoryᵒᵖ} (φ : n ⟶ m) (x : N.obj n) :
    extensionMap A B N φ ((1 : B) ⊗ₜ[_, augmentationHom A B n] x) =
      (1 : B) ⊗ₜ[(standardSimplicialRing A B).obj m, augmentationHom A B m]
        (show N.obj m from N.map φ x) := by
  rw [← ModuleCat.extendRestrictScalarsAdj_homEquiv_apply]
  simp only [extensionMap, Equiv.apply_symm_apply]
  rfl

set_option backward.defeqAttrib.useBackward true in
set_option backward.isDefEq.respectTransparency false in
/-- Degreewise underived extension of scalars along `P_• ⟶ B`, as a functor on simplicial
`P_•`-modules. Its left derived functor is derived tensor with `underline{B}`. -/
def extensionDegreewise :
    PresheafOfModules.{u} (standardSimplicialRing A B) ⥤
      (SimplexCategoryᵒᵖ ⥤ ModuleCat.{u} B) := by
  refine {
    obj N :=
      { obj n := (ModuleCat.extendScalars (augmentationHom A B n)).obj (N.obj n)
        map φ := extensionMap A B N φ
        map_id _ := ?_
        map_comp _ _ := ?_ }
    map {N N'} f :=
      { app n := (ModuleCat.extendScalars (augmentationHom A B n)).map (f.app n)
        naturality _ _ _ := ?_ }
    map_id _ := ?_
    map_comp _ _ := ?_
  }
  · rename_i n
    apply ModuleCat.ExtendScalars.hom_ext (f := augmentationHom A B n)
    intro x
    change extensionMap A B N (𝟙 n) ((1 : B) ⊗ₜ[_, augmentationHom A B n] x) =
      (1 : B) ⊗ₜ[(standardSimplicialRing A B).obj n, augmentationHom A B n] x
    erw [extensionMap_one_tmul A B N (𝟙 n) x]
    exact congrArg (fun y : N.obj n => (1 : B) ⊗ₜ[_, augmentationHom A B n] y)
      (show (N.map (𝟙 n)) x = (show N.obj n from x) from
        CategoryTheory.congr_fun (N.map_id n) x)
  · rename_i n m k φ ψ
    apply ModuleCat.ExtendScalars.hom_ext (f := augmentationHom A B n)
    intro x
    change extensionMap A B N (φ ≫ ψ) ((1 : B) ⊗ₜ[_, augmentationHom A B n] x) =
      extensionMap A B N ψ
        (extensionMap A B N φ ((1 : B) ⊗ₜ[_, augmentationHom A B n] x))
    erw [extensionMap_one_tmul A B N (φ ≫ ψ) x, extensionMap_one_tmul A B N φ x,
      extensionMap_one_tmul A B N ψ (show N.obj m from N.map φ x)]
    exact congrArg (fun y : N.obj k => (1 : B) ⊗ₜ[_, augmentationHom A B k] y)
      (N.map_comp_apply φ ψ x)
  · rename_i n m φ
    apply ModuleCat.ExtendScalars.hom_ext (f := augmentationHom A B n)
    intro x
    change (ModuleCat.extendScalars (augmentationHom A B m)).map (f.app m)
        (extensionMap A B N φ ((1 : B) ⊗ₜ[_, augmentationHom A B n] x)) =
      extensionMap A B N' φ
        ((ModuleCat.extendScalars (augmentationHom A B n)).map (f.app n)
          ((1 : B) ⊗ₜ[_, augmentationHom A B n] x))
    erw [extensionMap_one_tmul A B N φ x,
      ModuleCat.ExtendScalars.map_tmul (augmentationHom A B m) (f.app m),
      ModuleCat.ExtendScalars.map_tmul (augmentationHom A B n) (f.app n),
      extensionMap_one_tmul A B N' φ (f.app n x)]
    exact congrArg (fun y : N'.obj m => (1 : B) ⊗ₜ[_, augmentationHom A B m] y)
      (PresheafOfModules.naturality_apply f φ x)
  · rename_i N
    ext n : 1
    exact (ModuleCat.extendScalars (augmentationHom A B n)).map_id _
  · rename_i N N' N'' f g
    ext n : 1
    exact (ModuleCat.extendScalars (augmentationHom A B n)).map_comp _ _

/-- Unfolding of `extensionDegreewise` on objects: degreewise `extendScalars` along the
augmentation. -/
theorem extensionDegreewise_obj_obj
    (N : PresheafOfModules.{u} (standardSimplicialRing A B)) (n : SimplexCategoryᵒᵖ) :
    ((extensionDegreewise A B).obj N).obj n =
      (ModuleCat.extendScalars (augmentationHom A B n)).obj (N.obj n) :=
  rfl

/-- The constant simplicial `B`-module with value `M`. -/
def simplicialConstant (M : ModuleCat.{u} B) :
    SimplicialObject (ModuleCat.{u} (under A B).right) :=
  (Functor.const _).obj M

/-- Unfolding of `simplicialConstant`. -/
theorem simplicialConstant_obj (M : ModuleCat.{u} B) (n : SimplexCategoryᵒᵖ) :
    (simplicialConstant A B M).obj n = M :=
  rfl

/-- The simplicial `B`-module `Ω_{P_n/A} ⊗_{P_n} B ⊗_B M`, using that the cotangent terms are
`P_n`-flat. -/
def simplicialCotangent (M : ModuleCat.{u} B) :
    SimplicialObject (ModuleCat.{u} B) := by
  refine {
    obj n :=
      (CommRingCat.Under.CotangentComplex.simplicialModule
          (CommRingCat.of A) (under A B)).obj n ⊗ M
    map φ :=
      (CommRingCat.Under.CotangentComplex.simplicialModuleMap
          (CommRingCat.of A) (under A B) φ) ▷ M
    map_id _ := ?_
    map_comp _ _ := ?_
  }
  all_goals simp only [CommRingCat.Under.CotangentComplex.simplicialModuleMap_id,
    CommRingCat.Under.CotangentComplex.simplicialModuleMap_comp,
    id_whiskerRight, comp_whiskerRight]
  all_goals rfl

/-- Degreewise, `simplicialCotangent` is the base change of `Ω_{P_n/A}` tensored with `M`. -/
theorem simplicialCotangent_obj (M : ModuleCat.{u} B) (n : SimplexCategoryᵒᵖ) :
    (simplicialCotangent A B M).obj n =
      (CommRingCat.Under.CotangentComplex.simplicialModule
          (CommRingCat.of A) (under A B)).obj n ⊗ M :=
  rfl

/-- The cochain complex of `B`-modules obtained from `simplicialCotangent`. This is the
standard-resolution model of `L_{B/A} ⊗_B M`. -/
def tensorCochain (M : ModuleCat.{u} B) : CochainComplex (ModuleCat.{u} B) ℤ :=
  ((alternatingFaceMapComplex (ModuleCat.{u} B)).obj
      (simplicialCotangent A B M)).extend ComplexShape.embeddingDownNat

/-- The cohomological degree `-n` term of `tensorCochain` is the `n`-th simplicial cotangent
tensor term. -/
def tensorCochain_X (M : ModuleCat.{u} B) (n : ℕ) :
    (tensorCochain A B M).X (-n) ≅ (simplicialCotangent A B M).obj (op (SimplexCategory.mk n)) :=
  extendXIso
    ((alternatingFaceMapComplex (ModuleCat.{u} B)).obj (simplicialCotangent A B M))
    ComplexShape.embeddingDownNat (rfl : ComplexShape.embeddingDownNat.f n = -n)

/-- The cochain complex of `B`-modules obtained from the constant simplicial module `M`. -/
def constantComplex (M : ModuleCat.{u} B) : CochainComplex (ModuleCat.{u} B) ℤ :=
  ((alternatingFaceMapComplex (ModuleCat.{u} B)).obj
      (simplicialConstant A B M)).extend ComplexShape.embeddingDownNat

/-- The cohomological degree `-n` term of `constantComplex` is `M`. -/
def constantComplex_X (M : ModuleCat.{u} B) (n : ℕ) :
    (constantComplex A B M).X (-n) ≅ M :=
  extendXIso
    ((alternatingFaceMapComplex (ModuleCat.{u} B)).obj (simplicialConstant A B M))
    ComplexShape.embeddingDownNat (rfl : ComplexShape.embeddingDownNat.f n = -n)

/-- The degree-zero component of `constantToSingle` is the identification of the
simplicial value with `M`. -/
def constantComplex_X₀ (M : ModuleCat.{u} B) :
    (constantComplex A B M).X 0 ≅ M :=
  constantComplex_X A B M 0

/-- Differentials into degree `0` of `constantComplex` vanish after the identification with
`M`. -/
theorem constantToSingle_comp (M : ModuleCat.{u} B) (i : ℤ)
    (hi : ComplexShape.up ℤ |>.Rel i 0) :
    (constantComplex A B M).d i 0 ≫ (constantComplex_X₀ A B M).hom = 0 :=
  by
    have hi' : i = -1 := by
      change i + 1 = 0 at hi
      omega
    subst i
    let K := (alternatingFaceMapComplex (ModuleCat.{u} B)).obj
      (simplicialConstant A B M)
    change (K.extend ComplexShape.embeddingDownNat).d (-1) 0 ≫
      (K.extendXIso ComplexShape.embeddingDownNat (i := 0) (i' := 0) rfl).hom = 0
    have hd : K.d 1 0 = 0 := by
      dsimp only [K]
      rw [alternatingFaceMapComplex_obj_d, AlternatingFaceMapComplex.objD,
        Fin.sum_univ_two]
      change (1 : ℤ) • 𝟙 M + (-1 : ℤ) • 𝟙 M = 0
      simp
    rw [HomologicalComplex.extend_d_eq K ComplexShape.embeddingDownNat
      (i' := -1) (j' := 0) (i := 1) (j := 0) rfl rfl, hd]
    simp

/-- The quasi-isomorphism from the evaluation complex of `underline{M}` to the single
complex of `M`. -/
def constantToSingle (M : ModuleCat.{u} B) :
    constantComplex A B M ⟶ (HomologicalComplex.single (ModuleCat.{u} B) (up ℤ) 0).obj M :=
  HomologicalComplex.mkHomToSingle (constantComplex_X₀ A B M).hom (constantToSingle_comp A B M)

/-- The degree-zero component of `singleToConstant` is the inverse identification with `M`. -/
theorem singleToConstant_comp (M : ModuleCat.{u} B) (k : ℤ)
    (hk : ComplexShape.up ℤ |>.Rel 0 k) :
    (constantComplex_X₀ A B M).inv ≫ (constantComplex A B M).d 0 k = 0 :=
  by
    have hk' : k = 1 := by
      change 0 + 1 = k at hk
      omega
    subst k
    let K := (alternatingFaceMapComplex (ModuleCat.{u} B)).obj
      (simplicialConstant A B M)
    change (K.extendXIso ComplexShape.embeddingDownNat (i := 0) (i' := 0) rfl).inv ≫
      (K.extend ComplexShape.embeddingDownNat).d 0 1 = 0
    rw [HomologicalComplex.extend_d_from_eq_zero K ComplexShape.embeddingDownNat
      0 1 0 rfl (by simp)]
    simp

/-- The inverse comparison from the single complex of `M` to the evaluation complex of
`underline{M}`. -/
def singleToConstant (M : ModuleCat.{u} B) :
    (HomologicalComplex.single (ModuleCat.{u} B) (up ℤ) 0).obj M ⟶ constantComplex A B M :=
  HomologicalComplex.mkHomFromSingle (constantComplex_X₀ A B M).inv (singleToConstant_comp A B M)

end Algebra.CotangentComplex.Atiyah

end
