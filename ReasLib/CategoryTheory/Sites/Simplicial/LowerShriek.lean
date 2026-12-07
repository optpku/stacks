module

public import Mathlib.CategoryTheory.Limits.ExactFunctor
public import Mathlib.CategoryTheory.Limits.Shapes.Products
public import Mathlib.Algebra.Category.Grp.Preadditive
public import Mathlib.AlgebraicTopology.SimplexCategory.Basic
public import Mathlib.CategoryTheory.Preadditive.Biproducts
public import ReasLib.CategoryTheory.Limits.FiniteConnected.Preserves
public import ReasLib.CategoryTheory.Sites.Simplicial.Stage

/-!
# Component comparisons and exactness of simplicial lower shriek
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits Opposite
open scoped CategoryTheory.MorphismOfTopoiIn

noncomputable section

universe u v w

open Functor

namespace CategoryTheory.SimplicialSites

variable (C : SimplexCategory ⥤ Cat.{v, u}) (J : ∀ n, Precoverage (C.obj n))

/-- The composite `u_φ ⋙ ofStage m` is continuous for the stage and total topologies. -/
instance ofStage_comp_isContinuous {n m : SimplexCategory} (φ : n ⟶ m)
    [(C.map φ).toFunctor.IsContinuous (J n).toGrothendieck (J m).toGrothendieck]
    [(ofStage C m).IsContinuous (J m).toGrothendieck (topology C J)] :
    ((C.map φ).toFunctor ⋙ ofStage C m).IsContinuous
      (J n).toGrothendieck (topology C J) :=
  Functor.isContinuous_comp (C.map φ).toFunctor (ofStage C m)
    (J n).toGrothendieck (J m).toGrothendieck (topology C J)

variable [∀ n, HasWeakSheafify (J n).toGrothendieck (Type w)]
variable [∀ (m n : SimplexCategory) (φ : m ⟶ n) (P : (C.obj m)ᵒᵖ ⥤ Type w),
    ((C.map φ).toFunctor).op.HasLeftKanExtension P]
variable [IsMorphismDiagram C J]
variable [HasWeakSheafify (topology C J) (Type w)]
variable [∀ n, ∀ P : (C.obj n)ᵒᵖ ⥤ Type w, (ofStage C n).op.HasLeftKanExtension P]

/-- The natural transformation `(C.map φ) ⋙ ofStage m ⟶ ofStage n` whose component at `U`
is the total-category morphism `(φ, 𝟙 (u_φ U))`. -/
def stageInclusionWhisker {n m : SimplexCategory} (φ : n ⟶ m) :
    (C.map φ).toFunctor ⋙ ofStage C m ⟶ ofStage C n where
  app U := homMk φ (𝟙 ((C.map φ).toFunctor.obj U))
  naturality := sorry

/-- The component of `stageInclusionWhisker` at a stage object is `homMk φ (𝟙 _)`. -/
theorem stageInclusionWhisker_app {n m : SimplexCategory} (φ : n ⟶ m) (U : C.obj n) :
    (stageInclusionWhisker C φ).app U =
      (homMk φ (𝟙 ((C.map φ).toFunctor.obj U)) :
        ((C.map φ).toFunctor ⋙ ofStage C m).obj U ⟶ (ofStage C n).obj U) :=
  rfl

/-- The canonical component map `f_φ⁻¹ G ⟶ (g^{Sh}_{n!} G)_m`. -/
def sheafLowerShriek_component {n m : SimplexCategory} (φ : n ⟶ m)
    (G : Sheaf ((J n).toGrothendieck) (Type w)) :
    ((C.map φ).toFunctor.sheafPullback (Type w)
      (J n).toGrothendieck (J m).toGrothendieck).obj G ⟶
      (stageRestrict C J (Type w) m).obj ((sheafLowerShriek C J n).obj G) :=
  (((C.map φ).toFunctor.sheafAdjunctionContinuous (Type w)
      (J n).toGrothendieck (J m).toGrothendieck).homEquiv
    G ((stageRestrict C J (Type w) m).obj ((sheafLowerShriek C J n).obj G))).symm
  ((sheafLowerShriek_adjunction C J n).unit.app G ≫
    (sheafPushforwardContinuousNatTrans (stageInclusionWhisker C φ) (Type w)
        (J n).toGrothendieck (topology C J)).app ((sheafLowerShriek C J n).obj G) ≫
    (sheafPushforwardContinuousComp (C.map φ).toFunctor (ofStage C m) (Type w)
        (J n).toGrothendieck (J m).toGrothendieck (topology C J)).inv.app
      ((sheafLowerShriek C J n).obj G))

/-- The coproduct comparison morphism
`∐_{φ : n ⟶ m} f_φ⁻¹ G ⟶ (g^{Sh}_{n!} G)_m`. -/
def sheafLowerShriek_componentCoproductHom (n m : SimplexCategory)
    [HasColimitsOfShape (Discrete (n ⟶ m)) (Sheaf ((J m).toGrothendieck) (Type w))]
    (G : Sheaf ((J n).toGrothendieck) (Type w)) :
    (∐ fun φ : n ⟶ m =>
      ((C.map φ).toFunctor.sheafPullback (Type w)
        (J n).toGrothendieck (J m).toGrothendieck).obj G) ⟶
      (stageRestrict C J (Type w) m).obj ((sheafLowerShriek C J n).obj G) :=
  Sigma.desc fun φ => sheafLowerShriek_component C J φ G

/-- The coproduct comparison morphism is an isomorphism. -/
instance sheafLowerShriek_componentCoproductHom_isIso (n m : SimplexCategory)
    [HasColimitsOfShape (Discrete (n ⟶ m)) (Sheaf ((J m).toGrothendieck) (Type w))]
    (G : Sheaf ((J n).toGrothendieck) (Type w)) :
    IsIso (sheafLowerShriek_componentCoproductHom C J n m G) :=
  sorry

/-- The coproduct inclusion of `f_φ⁻¹ G` followed by the comparison is the component map. -/
theorem sheafLowerShriek_componentCoproduct_ι (n m : SimplexCategory)
    [HasColimitsOfShape (Discrete (n ⟶ m)) (Sheaf ((J m).toGrothendieck) (Type w))]
    (G : Sheaf ((J n).toGrothendieck) (Type w)) (φ : n ⟶ m) :
    Sigma.ι (fun ψ : n ⟶ m =>
        ((C.map ψ).toFunctor.sheafPullback (Type w)
          (J n).toGrothendieck (J m).toGrothendieck).obj G) φ ≫
      sheafLowerShriek_componentCoproductHom C J n m G =
      sheafLowerShriek_component C J φ G :=
  by
    apply Sigma.ι_desc

variable [∀ n, HasWeakSheafify (J n).toGrothendieck AddCommGrpCat.{w}]
variable [∀ (m n : SimplexCategory) (φ : m ⟶ n) (P : (C.obj m)ᵒᵖ ⥤ AddCommGrpCat.{w}),
    ((C.map φ).toFunctor).op.HasLeftKanExtension P]
variable [HasWeakSheafify (topology C J) AddCommGrpCat.{w}]
variable [∀ n, ∀ P : (C.obj n)ᵒᵖ ⥤ AddCommGrpCat.{w},
    (ofStage C n).op.HasLeftKanExtension P]

/-- The canonical component map `f_φ⁻¹ G ⟶ (g_{n!} G)_m` of abelian sheaves. -/
def abelianLowerShriek_component {n m : SimplexCategory} (φ : n ⟶ m)
    (G : Sheaf ((J n).toGrothendieck) AddCommGrpCat.{w}) :
    ((C.map φ).toFunctor.sheafPullback AddCommGrpCat.{w}
      (J n).toGrothendieck (J m).toGrothendieck).obj G ⟶
      (stageRestrict C J AddCommGrpCat.{w} m).obj ((abelianLowerShriek C J n).obj G) :=
  (((C.map φ).toFunctor.sheafAdjunctionContinuous AddCommGrpCat.{w}
      (J n).toGrothendieck (J m).toGrothendieck).homEquiv
    G ((stageRestrict C J AddCommGrpCat.{w} m).obj
      ((abelianLowerShriek C J n).obj G))).symm
  ((abelianLowerShriek_adjunction C J n).unit.app G ≫
    (sheafPushforwardContinuousNatTrans (stageInclusionWhisker C φ) AddCommGrpCat.{w}
        (J n).toGrothendieck (topology C J)).app ((abelianLowerShriek C J n).obj G) ≫
    (sheafPushforwardContinuousComp (C.map φ).toFunctor (ofStage C m) AddCommGrpCat.{w}
        (J n).toGrothendieck (J m).toGrothendieck (topology C J)).inv.app
      ((abelianLowerShriek C J n).obj G))

/-- The direct-sum comparison morphism
`∐_{φ : n ⟶ m} f_φ⁻¹ G ⟶ (g_{n!} G)_m` of abelian sheaves. -/
def abelianLowerShriek_componentBiproductHom (n m : SimplexCategory)
    [HasColimitsOfShape (Discrete (n ⟶ m))
      (Sheaf ((J m).toGrothendieck) AddCommGrpCat.{w})]
    (G : Sheaf ((J n).toGrothendieck) AddCommGrpCat.{w}) :
    (∐ fun φ : n ⟶ m =>
      ((C.map φ).toFunctor.sheafPullback AddCommGrpCat.{w}
        (J n).toGrothendieck (J m).toGrothendieck).obj G) ⟶
      (stageRestrict C J AddCommGrpCat.{w} m).obj ((abelianLowerShriek C J n).obj G) :=
  Sigma.desc fun φ => abelianLowerShriek_component C J φ G

/-- The abelian direct-sum comparison morphism is an isomorphism. -/
instance abelianLowerShriek_componentBiproductHom_isIso (n m : SimplexCategory)
    [HasColimitsOfShape (Discrete (n ⟶ m))
      (Sheaf ((J m).toGrothendieck) AddCommGrpCat.{w})]
    (G : Sheaf ((J n).toGrothendieck) AddCommGrpCat.{w}) :
    IsIso (abelianLowerShriek_componentBiproductHom C J n m G) :=
  sorry

/-- The direct-sum inclusion of `f_φ⁻¹ G` followed by the comparison is the component map. -/
theorem abelianLowerShriek_componentBiproduct_ι (n m : SimplexCategory)
    [HasColimitsOfShape (Discrete (n ⟶ m))
      (Sheaf ((J m).toGrothendieck) AddCommGrpCat.{w})]
    (G : Sheaf ((J n).toGrothendieck) AddCommGrpCat.{w}) (φ : n ⟶ m) :
    Sigma.ι (fun ψ : n ⟶ m =>
        ((C.map ψ).toFunctor.sheafPullback AddCommGrpCat.{w}
          (J n).toGrothendieck (J m).toGrothendieck).obj G) φ ≫
      abelianLowerShriek_componentBiproductHom C J n m G =
      abelianLowerShriek_component C J φ G :=
  by
    apply Sigma.ι_desc

end CategoryTheory.SimplicialSites

namespace CategoryTheory.SimplicialSites

variable (C : SimplexCategory ⥤ Cat.{v, u}) (J : ∀ n, Precoverage (C.obj n))
variable [∀ n, HasWeakSheafify (J n).toGrothendieck (Type w)]
variable [∀ (m n : SimplexCategory) (φ : m ⟶ n) (P : (C.obj m)ᵒᵖ ⥤ Type w),
    ((C.map φ).toFunctor).op.HasLeftKanExtension P]
variable [IsMorphismDiagram C J]

variable [HasWeakSheafify (topology C J) (Type w)]
variable [∀ n, HasSheafify (J n).toGrothendieck (Type w)]
variable [∀ n, ∀ P : (C.obj n)ᵒᵖ ⥤ Type w, (ofStage C n).op.HasLeftKanExtension P]
variable [∀ n, ∀ P : (C.obj n)ᵒᵖ ⥤ Type w, (ofStage C n).op.HasPointwiseRightKanExtension P]
variable [HasSheafify (topology C J) (Type w)]

/-- Type-valued stage lower shriek preserves finite connected limits. -/
instance sheafLowerShriek_preservesFiniteConnectedLimits (n : SimplexCategory)
    [∀ P : (C.obj n)ᵒᵖ ⥤ Type w, (ofStage C n).op.HasPointwiseLeftKanExtension P] :
    PreservesFiniteConnectedLimits (sheafLowerShriek C J n) :=
  sorry

variable [∀ n, HasWeakSheafify (J n).toGrothendieck AddCommGrpCat.{w}]
variable [HasWeakSheafify (topology C J) AddCommGrpCat.{w}]
variable [HasSheafify (topology C J) AddCommGrpCat.{w}]
variable [∀ n, ∀ P : (C.obj n)ᵒᵖ ⥤ AddCommGrpCat.{w}, (ofStage C n).op.HasLeftKanExtension P]
variable [∀ (m n : SimplexCategory) (φ : m ⟶ n) (P : (C.obj m)ᵒᵖ ⥤ AddCommGrpCat.{w}),
    ((C.map φ).toFunctor).op.HasLeftKanExtension P]

/-- Abelian stage lower shriek preserves finite limits and finite colimits. -/
theorem abelianLowerShriek_exact (n : SimplexCategory)
    [∀ P : (C.obj n)ᵒᵖ ⥤ AddCommGrpCat.{w},
      (ofStage C n).op.HasPointwiseLeftKanExtension P] :
    exactFunctor
      (Sheaf ((J n).toGrothendieck) AddCommGrpCat.{w})
      (Sheaf (topology C J) AddCommGrpCat.{w})
      (abelianLowerShriek C J n) :=
  sorry

end CategoryTheory.SimplicialSites

namespace CategoryTheory.SimplicialSites

variable (C : SimplexCategory ⥤ Cat.{v, u}) (J : ∀ n, Precoverage (C.obj n))
variable [∀ n, HasWeakSheafify (J n).toGrothendieck (Type w)]
variable [∀ (m n : SimplexCategory) (φ : m ⟶ n) (P : (C.obj m)ᵒᵖ ⥤ Type w),
    ((C.map φ).toFunctor).op.HasLeftKanExtension P]
variable [IsMorphismDiagram C J]

-- Finite sums exist as finite products in the preadditive category of sheaves.
attribute [local instance] HasFiniteBiproducts.of_hasFiniteProducts

/-- The degree-`m` direct sum in the stage lower-shriek formula, under the
original Type sheafification and structure-map Kan assumptions. -/
def componentSum (n m : SimplexCategory)
    (G : Sheaf (J n).toGrothendieck AddCommGrpCat.{w}) :
    Sheaf (J m).toGrothendieck AddCommGrpCat.{w} :=
  ∐ fun φ : n ⟶ m => (stageAbelianPullback C J φ).obj G

/-- The inclusion of the summand indexed by a specified simplex operator. -/
def componentSumι {n m : SimplexCategory} (φ : n ⟶ m)
    (G : Sheaf (J n).toGrothendieck AddCommGrpCat.{w}) :
    (stageAbelianPullback C J φ).obj G ⟶ componentSum C J n m G :=
  Sigma.ι (fun θ : n ⟶ m => (stageAbelianPullback C J θ).obj G) φ

/-- Morphisms on the component direct sums are induced summand by summand. -/
def componentSumMap {n : SimplexCategory} (m : SimplexCategory)
    {G H : Sheaf (J n).toGrothendieck AddCommGrpCat.{w}} (f : G ⟶ H) :
    componentSum C J n m G ⟶ componentSum C J n m H :=
  CategoryTheory.Limits.Sigma.map
    (f := fun φ : n ⟶ m => (stageAbelianPullback C J φ).obj G)
    (g := fun φ : n ⟶ m => (stageAbelianPullback C J φ).obj H)
    (fun φ => (stageAbelianPullback C J φ).map f)

/-- The direct-sum construction is functorial in the input abelian sheaf. -/
def componentSumFunctor (n m : SimplexCategory) :
    Sheaf (J n).toGrothendieck AddCommGrpCat.{w} ⥤
      Sheaf (J m).toGrothendieck AddCommGrpCat.{w} where
  obj := componentSum C J n m
  map := componentSumMap C J m
  map_id G := by
    simp only [componentSumMap, Functor.map_id]
    exact CategoryTheory.Limits.Sigma.map_id
  map_comp f g := by
    simp only [componentSumMap, Functor.map_comp]
    exact (CategoryTheory.Limits.Sigma.map_comp_map _ _).symm

/-- The map of component sums acts on each specified summand by inverse image. -/
theorem componentSumMap_ι {n : SimplexCategory} (m : SimplexCategory)
    {G H : Sheaf (J n).toGrothendieck AddCommGrpCat.{w}} (f : G ⟶ H) (φ : n ⟶ m) :
    componentSumι C J φ G ≫ componentSumMap C J m f =
      (stageAbelianPullback C J φ).map f ≫ componentSumι C J φ H :=
  CategoryTheory.Limits.Sigma.ι_map _ _

/-- The transition map is induced by composition of inverse images. It is
constructed using the actual abelian adjunction, so no preservation-of-sums
comparison needs to be inverted. -/
def componentSumTransition {n m k : SimplexCategory} (ψ : m ⟶ k)
    (G : Sheaf (J n).toGrothendieck AddCommGrpCat.{w}) :
    (stageAbelianPullback C J ψ).obj (componentSum C J n m G) ⟶
      componentSum C J n k G :=
  ((stageAbelianPullbackAdjunction C J ψ).homEquiv _ _).symm
    (Sigma.desc fun φ : n ⟶ m =>
      ((stageAbelianPullbackAdjunction C J ψ).homEquiv _ _)
        ((stageAbelianPullbackCompIso C J φ ψ).hom.app G ≫
          componentSumι C J (φ ≫ ψ) G))

/-- On a summand the transition is exactly inverse-image composition followed
by the inclusion indexed by the composite simplex operator. -/
theorem componentSumTransition_ι {n m k : SimplexCategory} (ψ : m ⟶ k)
    (G : Sheaf (J n).toGrothendieck AddCommGrpCat.{w}) (φ : n ⟶ m) :
    (stageAbelianPullback C J ψ).map (componentSumι C J φ G) ≫
        componentSumTransition C J ψ G =
      (stageAbelianPullbackCompIso C J φ ψ).hom.app G ≫
        componentSumι C J (φ ≫ ψ) G := by
  apply ((stageAbelianPullbackAdjunction C J ψ).homEquiv _ _).injective
  rw [Adjunction.homEquiv_naturality_left]
  simp only [componentSumTransition, Equiv.apply_symm_apply, componentSumι]
  exact Sigma.ι_desc _ _

end CategoryTheory.SimplicialSites
