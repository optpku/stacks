module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.LinearAlgebra.TensorProduct.Basic
public import Mathlib.RingTheory.TensorProduct.Basic
public import Mathlib.Topology.KrullDimension
public import ReasLib.AlgebraicGeometry.ChowCohomology.ChernClass.Reanchor
public import ReasLib.AlgebraicGeometry.Scheme.K0.VectorBundle.ChernCharacter
public import ReasLib.AlgebraicGeometry.ChowGroup.Rational
public import ReasLib.AlgebraicGeometry.ChowGroup.TotalFundamental
public import ReasLib.AlgebraicGeometry.Scheme.Regular
public import ReasLib.AlgebraicGeometry.Scheme.Morphism.Affine.Diagonal

@[expose] public section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open scoped BigOperators DirectSum TensorProduct Topology

noncomputable section

universe u

namespace AlgebraicGeometry.ChowGroup

/-- A finite Krull dimension supplies a truncation bound for Chern-character degrees. -/
noncomputable def chernDegreeBound {X : Type u} [TopologicalSpace X]
    (hdim : topologicalKrullDim X < ⊤) : ℕ :=
  (fun _ : topologicalKrullDim X < ⊤ =>
    ENat.toNat (WithBot.unbotD (0 : ℕ∞) (topologicalKrullDim X))) hdim

/-- Cap a homogeneous operational class onto the degree-`n` fundamental class. -/
noncomputable def capOnFundamental {S : Scheme.{u}} [UniversallyCatenary S]
    (δ : S → ℤ) [IsDimensionFunction δ] (X : Over S) [LocallyOfFiniteType X.hom]
    (p n : ℤ) :
    ChowCohomology.degree δ X.hom p →+ RelativeChow δ X (n - p) where
  toFun c :=
    c.cap (𝟙 (Over.mk X.hom)) (𝟙 (Over.mk X.hom)) (𝟙 (Over.mk X.hom))
      IsPullback.of_id_snd n (RelativeChow.fundamentalClass δ (Over.mk X.hom) n)
  map_zero' := sorry
  map_add' := sorry

/-- Evaluation of `capOnFundamental` is the identity-square cap of the fundamental class. -/
theorem capOnFundamental_apply {S : Scheme.{u}} [UniversallyCatenary S]
    (δ : S → ℤ) [IsDimensionFunction δ] (X : Over S) [LocallyOfFiniteType X.hom]
    (p n : ℤ) (c : ChowCohomology.degree δ X.hom p) :
    capOnFundamental δ X p n c =
      c.cap (𝟙 (Over.mk X.hom)) (𝟙 (Over.mk X.hom)) (𝟙 (Over.mk X.hom))
        IsPullback.of_id_snd n
        (RelativeChow.fundamentalClass δ (Over.mk X.hom) n) :=
  rfl

/-- Linear extension of Chern character followed by capping homogeneous components with
the fundamental class into total rational Chow. -/
noncomputable def chernCapFundamentalAdd {S : Scheme.{u}} [UniversallyCatenary S]
    (δ : S → ℤ) [IsDimensionFunction δ] (X : Over S) [LocallyOfFiniteType X.hom]
    [CompactSpace X.left] (classes : ChernClass.Theory δ X.hom)
    (hdim : topologicalKrullDim X.left < ⊤) :
    Scheme.VectorBundleK0 X.left →+ rationalChow δ X where
  toFun a :=
    ∑ i ∈ Finset.range (chernDegreeBound hdim + 1),
      ∑ n ∈ relativeDimensionDegrees δ X,
        TensorProduct.map
          (DirectSum.lof ℤ ℤ (fun d ↦ RelativeChow δ X d) (n - (i : ℤ)))
          (LinearMap.id : ℚ →ₗ[ℤ] ℚ)
          (TensorProduct.map (capOnFundamental δ X (i : ℤ) n).toIntLinearMap
            (LinearMap.id : ℚ →ₗ[ℤ] ℚ)
            (Scheme.VectorBundleK0.chernCharacter δ X.hom classes a i))
  map_zero' := sorry
  map_add' := sorry

/-- The rational Chern-cap-fundamental map, linearly extending `ch(-) ∩ [X]` over `Q`. -/
noncomputable def chernCapFundamental {S : Scheme.{u}} [UniversallyCatenary S]
    (δ : S → ℤ) [IsDimensionFunction δ] (X : Over S) [LocallyOfFiniteType X.hom]
    [CompactSpace X.left] (classes : ChernClass.Theory δ X.hom)
    (hdim : topologicalKrullDim X.left < ⊤) :
    TensorProduct ℤ (Scheme.VectorBundleK0 X.left) ℚ →+ rationalChow δ X :=
  let integralChernCap : Scheme.VectorBundleK0 X.left →ₗ[ℤ] rationalChow δ X :=
    @AddMonoidHom.toIntLinearMap (Scheme.VectorBundleK0 X.left) (rationalChow δ X)
      (Scheme.VectorBundleK0.instCommRing X.left).toAddCommGroup inferInstance
      (chernCapFundamentalAdd δ X classes hdim)
  let toLeftRational := (TensorProduct.comm ℤ (Total δ X) ℚ).toLinearMap.comp integralChernCap
  ((TensorProduct.comm ℤ ℚ (Total δ X)).toLinearMap.comp
    (((toLeftRational.liftBaseChange ℚ).restrictScalars ℤ).comp
      (TensorProduct.comm ℤ (Scheme.VectorBundleK0 X.left) ℚ).toLinearMap)).toAddMonoidHom

/-- On a pure tensor, `chernCapFundamental` scales the integral Chern-cap-fundamental map. -/
theorem chernCapFundamental_tmul {S : Scheme.{u}} [UniversallyCatenary S]
    (δ : S → ℤ) [IsDimensionFunction δ] (X : Over S) [LocallyOfFiniteType X.hom]
    [CompactSpace X.left] (classes : ChernClass.Theory δ X.hom)
    (hdim : topologicalKrullDim X.left < ⊤) (a : Scheme.VectorBundleK0 X.left) (q : ℚ) :
    chernCapFundamental δ X classes hdim (a ⊗ₜ[ℤ] q) =
      smulRationalChow δ X q (chernCapFundamentalAdd δ X classes hdim a) :=
  sorry

/-- The product represented by two rational vector-bundle classes is their product capped with the fundamental class through the Chern character. -/
noncomputable def rationalIntersectionProduct {S : Scheme.{u}} [UniversallyCatenary S]
    (δ : S → ℤ) [IsDimensionFunction δ] (X : Over S) [LocallyOfFiniteType X.hom]
    [CompactSpace X.left] (classes : ChernClass.Theory δ X.hom)
    (hdim : topologicalKrullDim X.left < ⊤)
    (α β : TensorProduct ℤ (Scheme.VectorBundleK0 X.left) ℚ) : rationalChow δ X :=
  chernCapFundamental δ X classes hdim (α * β)

/-- The rational intersection product is Chern-cap-fundamental of the `K₀ ⊗ Q` product. -/
theorem rationalIntersectionProduct_def {S : Scheme.{u}} [UniversallyCatenary S]
    (δ : S → ℤ) [IsDimensionFunction δ] (X : Over S) [LocallyOfFiniteType X.hom]
    [CompactSpace X.left] (classes : ChernClass.Theory δ X.hom)
    (hdim : topologicalKrullDim X.left < ⊤)
    (α β : TensorProduct ℤ (Scheme.VectorBundleK0 X.left) ℚ) :
    rationalIntersectionProduct δ X classes hdim α β =
      chernCapFundamental δ X classes hdim (α * β) :=
  rfl

section Regular

variable {S : Scheme.{u}} [UniversallyCatenary S] (δ : S → ℤ) [IsDimensionFunction δ]
variable (X : Over S) [LocallyOfFiniteType X.hom] [CompactSpace X.left]
variable [hRegular : Scheme.Regular X.left]
variable [hAffine : IsAffineHom (prod.lift (𝟙 X.left) (𝟙 X.left))]
variable (classes : ChernClass.Theory δ X.hom) (hdim : topologicalKrullDim X.left < ⊤)

include hRegular hAffine

/-- Chern character capped with the fundamental class identifies rational vector-bundle
K-theory with rational Chow homology on a quasi-compact regular finite-dimensional scheme
with affine diagonal. -/
theorem chernCapFundamental_bijective :
    Function.Bijective (chernCapFundamental δ X classes hdim) := sorry

/-- The canonical Chern-cap map with its Chow target lifted to the universe of vector-bundle
K-theory. This lets us view it as a morphism in `AddCommGrpCat`, whose objects share one universe. -/
noncomputable def chernCapFundamentalLift :
    TensorProduct ℤ (Scheme.VectorBundleK0 X.left) ℚ →+
      ULift.{u + 1, u} (rationalChow δ X) :=
  (((AddEquiv.ulift : ULift.{u + 1, u} (rationalChow δ X) ≃+ rationalChow δ X).symm).toAddMonoidHom).comp
    (chernCapFundamental δ X classes hdim)

/-- The Chern-cap-fundamental map is an isomorphism of additive commutative groups.

This packages the bijectivity statement for the already specified canonical map, so its inverse
is obtained from the categorical isomorphism rather than chosen as an unrelated set-theoretic
function. Its target is universe-lifted because the source and target of the original map have
different Lean universes. -/
theorem chernCapFundamental_isIso :
    IsIso (AddCommGrpCat.ofHom (chernCapFundamentalLift δ X classes hdim)) := by
  apply (ConcreteCategory.isIso_iff_bijective _).2
  change Function.Bijective
    ((AddEquiv.ulift : ULift.{u + 1, u} (rationalChow δ X) ≃+ rationalChow δ X).symm ∘
      chernCapFundamental δ X classes hdim)
  exact ((AddEquiv.ulift : ULift.{u + 1, u} (rationalChow δ X) ≃+ rationalChow δ X).symm).bijective.comp
    (chernCapFundamental_bijective δ X classes hdim)

/-- The additive Chern-cap equivalence induced by the isomorphism certificate for the
specified Chern-cap-fundamental map. -/
noncomputable def chernCapFundamentalEquiv :
    TensorProduct ℤ (Scheme.VectorBundleK0 X.left) ℚ ≃+ rationalChow δ X := by
  letI := chernCapFundamental_isIso δ X classes hdim
  let e := (asIso (AddCommGrpCat.ofHom (chernCapFundamentalLift δ X classes hdim))).addCommGroupIsoToAddEquiv
  exact e.trans
      (AddEquiv.ulift : ULift.{u + 1, u} (rationalChow δ X) ≃+ rationalChow δ X)

/-- Intersection of rational Chow classes is multiplication in rational vector-bundle K-theory
transported through Chern character capped with the fundamental class. -/
noncomputable def regularIntersectionProduct (α β : rationalChow δ X) : rationalChow δ X :=
  chernCapFundamentalEquiv δ X classes hdim
    ((chernCapFundamentalEquiv δ X classes hdim).symm α *
      (chernCapFundamentalEquiv δ X classes hdim).symm β)

/-- Intersection of Chern-cap images agrees with the product represented by the original
rational vector-bundle classes. -/
theorem regularIntersectionProduct_chernCapFundamental
    (α β : TensorProduct ℤ (Scheme.VectorBundleK0 X.left) ℚ) :
    regularIntersectionProduct δ X classes hdim
      (chernCapFundamental δ X classes hdim α) (chernCapFundamental δ X classes hdim β) =
        rationalIntersectionProduct δ X classes hdim α β := sorry

end Regular

end AlgebraicGeometry.ChowGroup
