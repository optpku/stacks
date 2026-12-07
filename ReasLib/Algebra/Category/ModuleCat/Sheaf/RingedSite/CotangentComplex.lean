module

public import ReasLib.Algebra.Category.ModuleCat.Sheaf.RingedSite.Differentials.BaseChange
public import ReasLib.Algebra.Category.ModuleCat.Sheaf.RingedSite.Differentials.Free
public import ReasLib.Algebra.Category.ModuleCat.Sheaf.ChangeOfRings
public import ReasLib.Algebra.Category.ModuleCat.Sheaf.TensorScalarExtension
public import ReasLib.Algebra.Homology.HomologicalComplex.Flat
public import ReasLib.Algebra.Category.ModuleCat.Sheaf.RingedSite.Tensor.Exact
public import ReasLib.CategoryTheory.Monoidal.Flat.Zero
public import ReasLib.Algebra.Category.ModuleCat.Presheaf.PullbackMixedUniverse
public import ReasLib.CategoryTheory.Adjunction.SimplicialResolution.Construction
public import ReasLib.CategoryTheory.Sites.AlgebraicSheaf.FreeAlgebra
public import Mathlib.Algebra.Category.Ring.Adjunctions
public import Mathlib.Algebra.Category.Ring.Colimits
public import Mathlib.Algebra.Category.Ring.FilteredColimits
public import Mathlib.Algebra.Category.Ring.Limits
public import Mathlib.Algebra.Homology.Embedding.Basic
public import Mathlib.Algebra.Homology.Embedding.Extend
public import ReasLib.Algebra.Homology.CochainComplex.Bounded
public import Mathlib.AlgebraicTopology.AlternatingFaceMapComplex
public import Mathlib.CategoryTheory.Sites.Adjunction
public import Mathlib.CategoryTheory.Sites.Limits
import Mathlib.Tactic.CrossRefAttribute

/-!
# Cotangent complexes of morphisms of commutative ring sheaves

This module owns the standard free-algebra resolution of a commutative algebra sheaf and the
associated complex of module sheaves `L_{B/A}`. The site object universe `c`, site morphism
universe `v`, and coefficient universe `w` are independent; module sections live in `w`.
Geometric specializations to morphisms of ringed topoi, spaces, and schemes consume this
owner rather than rebuilding the resolution.
-/

@[expose] public section

open CategoryTheory
open CategoryTheory.Limits
open Opposite
open AlgebraicTopology
open HomologicalComplex
open SheafOfModules.RingedSite
open scoped Simplicial ZeroObject

noncomputable section

universe c v w

namespace SheafOfModules.RingedSite.CotangentComplex

variable {C : Type c} [Category.{v} C] {J : GrothendieckTopology C}
variable [J.HasSheafCompose (forget₂ CommRingCat RingCat.{w})]
variable [J.HasSheafCompose (CategoryTheory.forget CommRingCat.{w})]
variable [HasWeakSheafify J CommRingCat.{w}]
variable [HasWeakSheafify J AddCommGrpCat.{w}]
variable [J.WEqualsLocallyBijective AddCommGrpCat.{w}]
variable [HasColimitsOfShape (Discrete WalkingPair) CommRingCat.{w}]

-- `Sheaf.adjunction` now exposes the sheaf-level binary coproduct requirement in its
-- type.  Build this canonical instance explicitly from the existing sheafification data
-- so that declarations whose types mention the adjunction do not trigger an expensive
-- typeclass search.
instance sheafColimitsOfWalkingPair :
    HasColimitsOfShape (Discrete WalkingPair) (Sheaf J CommRingCat.{w}) :=
  @CategoryTheory.Sheaf.instHasColimitsOfShape _ _ J CommRingCat.{w} _
    (Discrete WalkingPair) _ inferInstance (by infer_instance)

/-- The free-forgetful adjunction for commutative algebra sheaves under a fixed ring sheaf. -/
def freeForgetAdjunction (A : Sheaf J CommRingCat.{w}) :
    Sheaf.composeAndSheafify J CommRingCat.free ⋙ Under.costar A ⊣
      Under.forget A ⋙ sheafCompose J (CategoryTheory.forget CommRingCat.{w}) :=
  (Sheaf.adjunction J CommRingCat.adj).comp (Under.costarAdjForget A)

/-- The standard simplicial resolution of a commutative algebra sheaf, obtained by evaluating
the free-forgetful comonad. -/
def standardResolution (A : Sheaf J CommRingCat.{w}) (B : Under A) :
    SimplicialObject.Augmented (Under A) :=
  (Adjunction.SimplicialResolution.eval (freeForgetAdjunction A)).obj B

/-- Degree zero of the standard resolution is the canonical polynomial presentation `A[B]`. -/
theorem standardResolution_obj_zero (A : Sheaf J CommRingCat.{w}) (B : Under A) :
    (standardResolution A B).left.obj (op ⦋0⦌) =
      CategoryTheory.Sheaf.FreeAlgebra.Presentation.obj A B := rfl

/-- The degree-`n` algebra of the standard resolution of `B` over `A`. -/
abbrev standardTerm (A : Sheaf J CommRingCat.{w}) (B : Under A)
    (n : SimplexCategoryᵒᵖ) : Under A :=
  (standardResolution A B).left.obj n

/-- The augmentation map from a standard-resolution term to the resolved algebra sheaf. -/
abbrev standardAugmentation (A : Sheaf J CommRingCat.{w}) (B : Under A)
    (n : SimplexCategoryᵒᵖ) :
    (standardTerm A B n).right ⟶ B.right :=
  ((standardResolution A B).hom.app n).right

set_option backward.isDefEq.respectTransparency false in
/-- The evaluated augmentation is the iterated counit, degree by degree. This formula
keeps the explicit fold presentation available to consumers of the canonical resolution. -/
theorem standardAugmentation_eq_fold (A : Sheaf J CommRingCat.{w}) (B : Under A)
    (n : ℕ) :
    standardAugmentation A B (op ⦋n⦌) =
      (Endofunctor.iterate.fold (freeForgetAdjunction A).toComonad.toFunctor
        ((freeForgetAdjunction A).counit.app B) (n + 1)).right := by
  let G : Comonad (Under A) := (freeForgetAdjunction A).toComonad
  have h : (((Comonad.simplicialResolution.eval G).obj B).hom.app (op ⦋n⦌)) =
      Endofunctor.iterate.fold G.toFunctor (G.ε.app B) (n + 1) := by
    change ((Comonad.simplicialResolution.augmentation G).app (op ⦋n⦌)).app B = _
    induction n with
    | zero =>
        rw [Comonad.simplicialResolution.augmentation.app_zero]
        change G.ε.app B = G.toFunctor.map (𝟙 B) ≫ G.ε.app B
        rw [G.toFunctor.map_id, Category.id_comp]
    | succ n ih =>
        have hface : (G.simplicialResolution.δ (Fin.last (n + 1))).app B =
            G.ε.app ((Endofunctor.iterate G.toFunctor (n + 1)).obj B) := by
          calc
            _ = (IteratedEndofunctor.face G.ε n (Fin.last (n + 1))).app B :=
              congrArg (fun α ↦ α.app B) (Comonad.simplicialResolution.face G _)
            _ = _ := by
              cases n with
              | zero =>
                  change (IteratedEndofunctor.face G.ε 0 (1 : Fin 2)).app B = _
                  rw [IteratedEndofunctor.face.zero_one]
                  change G.ε.app (G.obj B) ≫ 𝟙 (G.obj B) = G.ε.app (G.obj B)
                  exact Category.comp_id _
              | succ n =>
                  rw [IteratedEndofunctor.face.succ_last]
                  change G.ε.app ((Endofunctor.iterate G.toFunctor (n + 1 + 1)).obj B) ≫ 𝟙 _ = _
                  exact Category.comp_id _
        have h := congrArg (fun α ↦ α.app B)
          ((Comonad.simplicialResolution.augmentation G).naturality
            (SimplexCategory.δ (Fin.last (n + 1))).op)
        change (G.simplicialResolution.δ (Fin.last (n + 1))).app B ≫
            ((Comonad.simplicialResolution.augmentation G).app (op ⦋n⦌)).app B =
          ((Comonad.simplicialResolution.augmentation G).app (op ⦋n + 1⦌)).app B ≫ 𝟙 B at h
        erw [hface, ih, Category.comp_id] at h
        erw [← h]
        exact (G.ε.naturality (Endofunctor.iterate.fold G.toFunctor (G.ε.app B) (n + 1))).symm
  exact congrArg (fun f ↦ f.right) h

/-- The actual sheaf of generators of a standard-resolution term: the underlying sheaf
of the preceding comonad iterate. -/
def standardGenerators (A : Sheaf J CommRingCat.{w}) (B : Under A)
    (n : SimplexCategoryᵒᵖ) : Sheaf J (Type w) :=
  (sheafForget J).obj
    (((Endofunctor.iterate (freeForgetAdjunction A).toComonad.toFunctor n.unop.len).obj B).right)

/-- Every standard term is the free algebra on its preceding comonad iterate. -/
theorem standardTerm_eq_free (A : Sheaf J CommRingCat.{w}) (B : Under A)
    (n : SimplexCategoryᵒᵖ) :
    standardTerm A B n = Sheaf.FreeAlgebra.obj A (standardGenerators A B n) := by
  rfl

/-- The morphism of standard-resolution terms induced by a simplex operator. -/
def standardMap (A : Sheaf J CommRingCat.{w}) (B : Under A)
    {n m : SimplexCategoryᵒᵖ} (f : n ⟶ m) :
    standardTerm A B n ⟶ standardTerm A B m :=
  (standardResolution A B).left.map f

/-- The map of relative differentials induced by a simplex operator of the standard
resolution. -/
def simplicialDifferentialsMap (A : Sheaf J CommRingCat.{w}) (B : Under A)
    {n m : SimplexCategoryᵒᵖ} (f : n ⟶ m) :
    relativeDifferentials (standardTerm A B n).hom ⟶
      (restrictionAlong (standardMap A B f).right).obj
        (relativeDifferentials (standardTerm A B m).hom) :=
  RelativeDifferentials.map
    ⟨(Category.id_comp (standardTerm A B m).hom).trans (standardMap A B f).w.symm⟩

/-- The standard-resolution augmentation is natural in the simplex category. -/
theorem standardMap_comp_augmentation (A : Sheaf J CommRingCat.{w}) (B : Under A)
    {n m : SimplexCategoryᵒᵖ} (f : n ⟶ m) :
    (standardMap A B f).right ≫ standardAugmentation A B m =
      standardAugmentation A B n := by
  exact (congrArg (fun k ↦ k.right)
    ((standardResolution A B).hom.naturality f)).trans (Category.comp_id _)

/-- Forgetting commutativity identifies the two successive restriction paths of a simplex
operator. -/
theorem standardMap_comp_augmentation_ringSheaf
    (A : Sheaf J CommRingCat.{w}) (B : Under A)
    {n m : SimplexCategoryᵒᵖ} (f : n ⟶ m) :
    ringSheafMap (standardAugmentation A B n) =
      ringSheafMap (standardMap A B f).right ≫
        ringSheafMap (standardAugmentation A B m) := by
  rw [← standardMap_comp_augmentation A B f]
  rfl

/-- When the coefficient universe contains both site universes, the existing
mixed-universe module pullback supplies all same-site restriction right adjoints. -/
instance restrictionRightAdjoints
    {D : Type c} [Category.{v} D] {K : GrothendieckTopology D}
    [HasWeakSheafify K AddCommGrpCat.{max c v}]
    [K.WEqualsLocallyBijective AddCommGrpCat.{max c v}] :
    ∀ {R R' : Sheaf K RingCat.{max c v}} (α : R ⟶ R'),
      (SheafOfModules.restrictScalars.{max c v} α).IsRightAdjoint := by
  intro R R' α
  exact ((@SheafOfModules.PullbackConstruction.adjunction
    D _ D _ K K (𝟭 _) R R' _ (ChangeOfRings.homOverId α)
    (PresheafOfModules.MixedUniversePullback.isRightAdjoint _) inferInstance _).ofNatIsoRight
      (ChangeOfRings.pushforwardIso α)).isRightAdjoint

/-- Explicit scalar extension: sectionwise tensor product followed by sheafification.
No left adjoint is selected from an existence assertion. -/
def scalarExtension {R S : Sheaf J CommRingCat.{w}} (α : R ⟶ S) :
    SheafOfModules.{w} (ringSheaf J R) ⥤ SheafOfModules.{w} (ringSheaf J S) :=
  TensorScalarExtension.functor (ringSheafMap α)
    (fun U x y ↦ @mul_comm (R.obj.obj U) _ x y)
    (fun U x y ↦ @mul_comm (S.obj.obj U) _ x y)

set_option backward.defeqAttrib.useBackward true in
set_option backward.isDefEq.respectTransparency false in
/-- The tensor/sheafification Hom correspondence for the explicit scalar extension. -/
@[no_expose] def scalarAdjunction {R S : Sheaf J CommRingCat.{w}} (α : R ⟶ S) :
    scalarExtension α ⊣ restrictionAlong α :=
  Adjunction.mkOfHomEquiv
    { homEquiv := TensorScalarExtension.homEquiv (ringSheafMap α)
        (fun U x y ↦ @mul_comm (R.obj.obj U) _ x y)
        (fun U x y ↦ @mul_comm (S.obj.obj U) _ x y)
      homEquiv_naturality_left_symm := by
        intros
        dsimp [TensorScalarExtension.homEquiv, Functor.FullyFaithful.homEquiv]
        erw [Adjunction.homEquiv_naturality_left_symm,
          Adjunction.homEquiv_naturality_left_symm]
        simp only [scalarExtension, TensorScalarExtension.functor, Functor.comp_map,
          Functor.map_comp, Category.assoc]
        rfl
      homEquiv_naturality_right := by
        intros
        dsimp [TensorScalarExtension.homEquiv, Functor.FullyFaithful.homEquiv]
        erw [Adjunction.homEquiv_naturality_right,
          Adjunction.homEquiv_naturality_right]
        rfl }

set_option backward.isDefEq.respectTransparency false in
/-- Morphisms out of an explicit scalar extension are determined after precomposing
with its tensor/sheafification unit. -/
theorem scalarExtension_hom_ext {R S : Sheaf J CommRingCat.{w}} (α : R ⟶ S)
    {M : SheafOfModules.{w} (ringSheaf J R)}
    {N : SheafOfModules.{w} (ringSheaf J S)}
    {f g : (scalarExtension α).obj M ⟶ N}
    (h : (scalarAdjunction α).unit.app M ≫ (restrictionAlong α).map f =
      (scalarAdjunction α).unit.app M ≫ (restrictionAlong α).map g) : f = g := by
  apply ((scalarAdjunction α).homEquiv M N).injective
  exact h

/-- The legacy scalar-extension interface is supported by the explicit adjunction. -/
instance scalarRestrictionRightAdjoint {R S : Sheaf J CommRingCat.{w}} (α : R ⟶ S) :
    (SheafOfModules.restrictScalars.{w} (ringSheafMap α)).IsRightAdjoint :=
  (scalarAdjunction α).isRightAdjoint

/-- The specified uniqueness comparison with the legacy scalar-extension functor.
This is an isomorphism, not a definitional identification of the two models. -/
def scalarExtensionIso {R S : Sheaf J CommRingCat.{w}} (α : R ⟶ S) :
    scalarExtension α ≅ ChangeOfRings.extendScalars (ringSheafMap α) :=
  ChangeOfRings.extendScalarsIso (ringSheafMap α) (scalarAdjunction α)

/-- The historical extension/restriction adjunction, kept behind a small opaque
facade for consumers whose public terms use `extendScalars`. -/
@[no_expose] def legacyScalarAdjunction {R S : Sheaf J CommRingCat.{w}} (α : R ⟶ S) :
    ChangeOfRings.extendScalars (ringSheafMap α) ⊣ restrictionAlong α :=
  ChangeOfRings.extendRestrictAdjunction (ringSheafMap α)

/-- The explicit tensor/sheafification standard term. -/
def tensorStandardModuleTerm (A : Sheaf J CommRingCat.{w}) (B : Under A)
    (n : SimplexCategoryᵒᵖ) : SheafOfModules.{w} (ringSheaf J B.right) :=
  (scalarExtension (standardAugmentation A B n)).obj
    (relativeDifferentials (standardTerm A B n).hom)

/-- The legacy public standard term, retained for existing consumers. -/
def standardModuleTerm (A : Sheaf J CommRingCat.{w}) (B : Under A)
    (n : SimplexCategoryᵒᵖ) : SheafOfModules.{w} (ringSheaf J B.right) :=
  (ChangeOfRings.extendScalars (ringSheafMap (standardAugmentation A B n))).obj
    (relativeDifferentials (standardTerm A B n).hom)

/-- The concrete standard tensor term compared with the legacy extension term. -/
def standardModuleTermIso (A : Sheaf J CommRingCat.{w}) (B : Under A)
    (n : SimplexCategoryᵒᵖ) :
    tensorStandardModuleTerm A B n ≅ standardModuleTerm A B n :=
  (scalarExtensionIso (standardAugmentation A B n)).app _

/-- The map of explicit tensor terms induced by a simplicial operator. -/
def tensorSimplicialModuleMap (A : Sheaf J CommRingCat.{w}) (B : Under A)
    {n m : SimplexCategoryᵒᵖ} (f : n ⟶ m) :
    tensorStandardModuleTerm A B n ⟶ tensorStandardModuleTerm A B m :=
  ((scalarAdjunction (standardAugmentation A B n)).homEquiv _ _).symm
    (simplicialDifferentialsMap A B f ≫
      (restrictionAlong (standardMap A B f).right).map
        ((scalarAdjunction (standardAugmentation A B m)).unit.app _) ≫
      (SheafOfModules.Restriction.compIso'
          (ringSheafMap (standardMap A B f).right) (ringSheafMap (standardAugmentation A B m))
          (ringSheafMap (standardAugmentation A B n))
          (standardMap_comp_augmentation_ringSheaf A B f)).hom.app _)

/-- The actual differential module of each standard free-algebra term is flat after
extension along the standard augmentation. -/
theorem standardModuleTerm_isFlat [HasSheafify J AddCommGrpCat.{w}]
    (A : Sheaf J CommRingCat.{w}) (B : Under A) (n : SimplexCategoryᵒᵖ) :
    CategoryTheory.MonoidalCategory.IsFlat (standardModuleTerm A B n) := by
  exact RelativeDifferentials.Free.isFlat_extend A (standardGenerators A B n)
    B.right (standardAugmentation A B n)

/-- The map of `B`-modules induced by a simplicial operator of the standard resolution. -/
def simplicialModuleMap (A : Sheaf J CommRingCat.{w}) (B : Under A)
    {n m : SimplexCategoryᵒᵖ} (f : n ⟶ m) :
    standardModuleTerm A B n ⟶ standardModuleTerm A B m :=
  ((legacyScalarAdjunction (standardAugmentation A B n)).homEquiv _ _).symm
    (simplicialDifferentialsMap A B f ≫
      (restrictionAlong (standardMap A B f).right).map
        ((legacyScalarAdjunction (standardAugmentation A B m)).unit.app _) ≫
      (SheafOfModules.Restriction.compIso'
          (ringSheafMap (standardMap A B f).right) (ringSheafMap (standardAugmentation A B m))
          (ringSheafMap (standardAugmentation A B n))
          (standardMap_comp_augmentation_ringSheaf A B f)).hom.app _)

/-- The identity simplicial operator acts as the identity on the associated module. -/
theorem simplicialModuleMap_id (A : Sheaf J CommRingCat.{w}) (B : Under A)
    (n : SimplexCategoryᵒᵖ) :
    simplicialModuleMap A B (𝟙 n) = 𝟙 _ := sorry

/-- Simplicial-operator composition is preserved by the associated module maps. -/
theorem simplicialModuleMap_comp (A : Sheaf J CommRingCat.{w}) (B : Under A)
    {n m k : SimplexCategoryᵒᵖ} (f : n ⟶ m) (g : m ⟶ k) :
    simplicialModuleMap A B (f ≫ g) =
      simplicialModuleMap A B f ≫ simplicialModuleMap A B g := sorry

/-- The simplicial `B`-module `Ω_{P_•/A} ⊗_{P_•} B` attached to the standard resolution. -/
def simplicialModule (A : Sheaf J CommRingCat.{w}) (B : Under A) :
    SimplicialObject (SheafOfModules.{w} (ringSheaf J B.right)) where
  obj n := standardModuleTerm A B n
  map f := simplicialModuleMap A B f
  map_id n := simplicialModuleMap_id A B n
  map_comp f g := simplicialModuleMap_comp A B f g

/-- Identifying the augmentation point of the standard resolution with the resolved algebra. -/
theorem standardResolution_right (A : Sheaf J CommRingCat.{w}) (B : Under A) :
    (standardResolution A B).right = B := rfl

/-- The cotangent complex `L_{B/A}` of a morphism of commutative ring sheaves, as the
alternating-face cochain complex of the standard-resolution simplicial module. -/
def obj (A : Sheaf J CommRingCat.{w}) (B : Under A) :
    CochainComplex (SheafOfModules.{w} (ringSheaf J B.right)) ℤ :=
  ((alternatingFaceMapComplex (SheafOfModules.{w} (ringSheaf J B.right))).obj
      (simplicialModule A B)).extend ComplexShape.embeddingDownNat

/-- Reusable notation for the cotangent complex of a morphism of commutative ring sheaves. -/
scoped[SheafOfModules.RingedSite.CotangentComplex] notation:max "L(" φ ")" =>
  SheafOfModules.RingedSite.CotangentComplex.obj _ (Under.mk φ)

/-- The cohomological degree `-n` term of `L_{B/A}` is the `n`-th simplicial tensor term. -/
def objXIso (A : Sheaf J CommRingCat.{w}) (B : Under A) (n : ℕ) :
    (obj A B).X (-n) ≅ (simplicialModule A B).obj (op ⦋n⦌) :=
  extendXIso
    ((alternatingFaceMapComplex (SheafOfModules.{w} (ringSheaf J B.right))).obj
      (simplicialModule A B))
    ComplexShape.embeddingDownNat (rfl : ComplexShape.embeddingDownNat.f n = -n)

/-- The cohomological degree `-n` component of `L_{B/A}` agrees with the simplicial tensor
term in degree `n`. -/
theorem obj_X (A : Sheaf J CommRingCat.{w}) (B : Under A) (n : ℕ) :
    (obj A B).X (-n) = (simplicialModule A B).obj (op ⦋n⦌) := sorry

/-- `L_{B/A}` vanishes in strictly positive cohomological degrees. -/
theorem isZero_obj_X_of_pos (A : Sheaf J CommRingCat.{w}) (B : Under A)
    {n : ℤ} (hn : 0 < n) : IsZero ((obj A B).X n) := by
  apply HomologicalComplex.isZero_extend_X
  intro i
  change -(i : ℤ) ≠ n
  lia

/-- Flatness of the actual standard module terms suffices for flatness of the
standard cochain representative. Negative degrees use `objXIso`; positive degrees vanish. -/
theorem isTermwiseFlat_of_standardModuleTerm
    [HasSheafify J AddCommGrpCat.{w}]
    (A : Sheaf J CommRingCat.{w}) (B : Under A)
    (hFlat : ∀ n : ℕ, CategoryTheory.MonoidalCategory.IsFlat
      (standardModuleTerm A B (op ⦋n⦌))) :
    HomologicalComplex.IsTermwiseFlat (obj A B) := by
  intro i
  by_cases hi : 0 < i
  · exact CategoryTheory.MonoidalCategory.IsFlat.ofIso
      (CategoryTheory.MonoidalCategory.zero_isFlat)
      (isZero_obj_X_of_pos A B hi).isoZero.symm
  · obtain ⟨n, rfl⟩ : ∃ n : ℕ, i = -(n : ℤ) := by
      exact ⟨(-i).toNat, by rw [Int.toNat_of_nonneg (by omega)]; omega⟩
    exact CategoryTheory.MonoidalCategory.IsFlat.ofIso (hFlat n) (objXIso A B n).symm

/-- The standard cotangent representative has flat terms in every cohomological degree. -/
theorem obj_isTermwiseFlat [HasSheafify J AddCommGrpCat.{w}]
    (A : Sheaf J CommRingCat.{w}) (B : Under A) :
    HomologicalComplex.IsTermwiseFlat (obj A B) :=
  isTermwiseFlat_of_standardModuleTerm A B (fun n ↦ standardModuleTerm_isFlat A B (op ⦋n⦌))

/-- The standard cotangent complex is bounded above by zero, since the associated
simplicial complex is placed in nonpositive cohomological degrees. -/
theorem obj_boundedAbove (A : Sheaf J CommRingCat.{w}) (B : Under A) :
    CochainComplex.minus (SheafOfModules.{w} (ringSheaf J B.right)) (obj A B) := by
  refine ⟨0, ?_⟩
  rw [CochainComplex.isStrictlyLE_iff]
  intro n hn
  exact isZero_obj_X_of_pos A B hn

end SheafOfModules.RingedSite.CotangentComplex
