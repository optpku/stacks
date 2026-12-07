module

public import Mathlib.AlgebraicGeometry.ResidueField
public import Mathlib.RingTheory.DedekindDomain.Basic
public import Mathlib.Topology.JacobsonSpace
public import Mathlib.Topology.KrullDimension
public import ReasLib.AlgebraicGeometry.Scheme.Morphism.Birational
public import ReasLib.AlgebraicGeometry.Scheme.Morphism.PointsOver
public import ReasLib.AlgebraicGeometry.Scheme.Morphism.ResidueField
public import ReasLib.AlgebraicGeometry.Scheme.Normalization.FiniteComponents
public import ReasLib.AlgebraicGeometry.Scheme.Normalization.LocallyNoetherian
public import ReasLib.AlgebraicGeometry.Scheme.Normalization.Stalk.FiniteComponents

@[expose] public section

/-!
# Normalization of locally Noetherian curves

The declarations here are curve-level consequences of the normalization
construction.  Generic normalization objects and stalk constructions remain
in their own smaller leaves.
-/

open AlgebraicGeometry CategoryTheory TopologicalSpace
open scoped AlgebraicGeometry

noncomputable section

universe u

namespace AlgebraicGeometry.Scheme.Normalization.Curve

variable {X : Scheme.{u}} [IsLocallyNoetherian X]

/-- A one-dimensional locally Noetherian scheme has integral normalization morphism. -/
theorem isIntegralTo (hdim : topologicalKrullDim X = 1) :
    IsIntegralHom X.normalizationTo := by
  infer_instance

/-- A one-dimensional locally Noetherian scheme has surjective normalization morphism. -/
theorem surjectiveTo (hdim : topologicalKrullDim X = 1) :
    Surjective X.normalizationTo := Normalization.surjective X

/-- Normalization induces a bijection on irreducible components of a locally Noetherian curve. -/
theorem normalizationTo_bijOn_irreducibleComponents
    (hdim : topologicalKrullDim X = 1) :
    Set.BijOn (fun Z : Set X.normalization ↦ X.normalizationTo '' Z)
      (irreducibleComponents X.normalization) (irreducibleComponents X) := by
  have hgeneric := Normalization.bijOn_genericPoints X
  have himage (η : X.normalization) :
      X.normalizationTo '' closure {η} = closure {X.normalizationTo η} := by
    rw [← X.normalizationTo.isClosedMap.closure_image_eq_of_continuous
      X.normalizationTo.continuous, Set.image_singleton]
  refine ⟨?_, ?_, ?_⟩
  · intro Z hZ
    change X.normalizationTo '' Z ∈ irreducibleComponents X
    let η := genericPoints.ofComponent ⟨Z, hZ⟩
    have hη : closure {η.1} = Z := genericPoints.isGenericPoint_ofComponent ⟨Z, hZ⟩
    rw [← hη, himage]
    exact hgeneric.mapsTo η.2
  · intro Z hZ W hW hZW
    change X.normalizationTo '' Z = X.normalizationTo '' W at hZW
    let η := genericPoints.ofComponent ⟨Z, hZ⟩
    let ξ := genericPoints.ofComponent ⟨W, hW⟩
    have hη : closure {η.1} = Z := genericPoints.isGenericPoint_ofComponent ⟨Z, hZ⟩
    have hξ : closure {ξ.1} = W := genericPoints.isGenericPoint_ofComponent ⟨W, hW⟩
    have he : X.normalizationTo η.1 = X.normalizationTo ξ.1 := by
      apply isGenericPoint_closure.eq
      show closure {X.normalizationTo ξ.1} = closure {X.normalizationTo η.1}
      rw [← himage, ← himage, hη, hξ, hZW]
    have hηξ := hgeneric.injOn η.2 ξ.2 he
    exact hη.symm.trans ((congrArg (fun x : X.normalization ↦ closure {x}) hηξ).trans hξ)
  · intro Z hZ
    let η := genericPoints.ofComponent ⟨Z, hZ⟩
    have hη : closure {η.1} = Z := genericPoints.isGenericPoint_ofComponent ⟨Z, hZ⟩
    obtain ⟨ξ, hξ, hξη⟩ := hgeneric.surjOn η.2
    exact ⟨closure {ξ}, hξ, (himage ξ).trans (by rw [hξη, hη])⟩

/-- The normalization morphism of a locally Noetherian curve factors through its reduction. -/
theorem factorsThroughReduction (hdim : topologicalKrullDim X = 1) :
    ∃ νred : X.normalization ⟶ X.reduction,
      νred ≫ X.reductionι = X.normalizationTo :=
  Normalization.factorsThroughReduction X

/-- A factor of the normalization through reduction is the normalization of the reduction. -/
theorem reductionFactorIsNormalization (hdim : topologicalKrullDim X = 1)
    {νred : X.normalization ⟶ X.reduction}
    (hνred : νred ≫ X.reductionι = X.normalizationTo) :
    ∃ e : X.normalization ≅ X.reduction.normalization,
      νred = e.hom ≫ X.reduction.normalizationTo :=
  Normalization.reductionFactorIsNormalization X hνred

/-- A factor of the normalization through reduction is birational. -/
theorem reductionFactorIsBirational (hdim : topologicalKrullDim X = 1)
    {νred : X.normalization ⟶ X.reduction}
    (hνred : νred ≫ X.reductionι = X.normalizationTo) :
    IsBirational νred := sorry

/-- At a closed point of a locally Noetherian curve, the normalization pushforward stalk is the
integral closure in the total quotient ring of the reduced local ring. -/
theorem pushforwardStalkEquivReducedIntegralClosure (hdim : topologicalKrullDim X = 1)
    (x : X) (hx : x ∈ closedPoints X) :
    ∃ e : Stalk.pushforward X x ≃+* Stalk.reducedIntegralClosure X x,
      e.toRingHom.comp (Stalk.pushforwardMap X x) =
        algebraMap (X.presheaf.stalk x) (Stalk.reducedIntegralClosure X x) :=
  Stalk.pushforward_exists_ringEquiv_reducedIntegralClosure X x

/-- Every fiber of the normalization morphism of a locally Noetherian curve is finite. -/
theorem fiberFinite (hdim : topologicalKrullDim X = 1) (x : X) :
    (X.normalizationTo.pointsOver x).Finite := sorry

/-- Normalization induces finite residue-field extensions on a locally Noetherian curve. -/
theorem residueFieldFinite (hdim : topologicalKrullDim X = 1) (xν : X.normalization) :
    Module.Finite (X.residueField (X.normalizationTo xν))
      (X.normalization.residueField xν) := sorry

/-- A normalization point over `x` has residue field finite over `κ(x)` on a
locally Noetherian curve. -/
theorem residueFieldFiniteOver
    (hdim : topologicalKrullDim X = 1) (x : X)
    (xν : X.normalizationTo.pointsOver x) :
    Module.Finite (X.residueField x) (X.normalization.residueField xν) := by
  rcases xν with ⟨xν, rfl⟩
  exact residueFieldFinite hdim xν

/-- Every affine open of the normalization of a locally Noetherian curve is the spectrum of a
finite product of Dedekind domains. -/
theorem affineOpenIsoFiniteProductDedekind (hdim : topologicalKrullDim X = 1)
    (U : X.normalization.affineOpens) :
    ∃ (ι : Type u) (_hι : Finite ι) (R : ι → CommRingCat.{u})
      (e : (U : X.normalization.Opens).toScheme ≅ Spec (CommRingCat.of (Π i, R i))),
      ∀ i, IsDedekindDomain (R i) := sorry

/-- The normalization of a locally Noetherian curve has a pairwise-disjoint cover by integral,
normal, locally Noetherian open subschemes. -/
theorem existsDisjointOpenCover (hdim : topologicalKrullDim X = 1) :
    ∃ (ι : Type u) (U : ι → X.normalization.Opens),
      TopologicalSpace.IsOpenCover U ∧
        Pairwise (fun i j ↦ Disjoint (U i : Set X.normalization) (U j : Set X.normalization)) ∧
          ∀ i, IsIntegral (U i).toScheme ∧
            (U i).toScheme.isNormal ∧ IsLocallyNoetherian (U i).toScheme := by
  haveI : IsLocallyNoetherian X.normalization := by
    constructor
    intro V
    obtain ⟨ι, hι, R, e, hR⟩ := affineOpenIsoFiniteProductDedekind hdim V
    letI : Finite ι := hι
    letI : ∀ i, IsDedekindDomain (R i) := hR
    haveI : IsLocallyNoetherian (V : X.normalization.Opens).toScheme :=
      isLocallyNoetherian_of_isOpenImmersion e.hom
    haveI : IsNoetherianRing Γ((V : X.normalization.Opens).toScheme, ⊤) :=
      IsLocallyNoetherian.component_noetherian
        ⟨⊤, isAffineOpen_top (V : X.normalization.Opens).toScheme⟩
    exact isNoetherianRing_of_ringEquiv _
      (V : X.normalization.Opens).topIso.commRingCatIsoToRingEquiv
  obtain ⟨ι, U, hcover, hdisjoint, hU⟩ := Normalization.cover X
  exact ⟨ι, U, hcover, hdisjoint, fun i ↦ ⟨(hU i).1, (hU i).2, inferInstance⟩⟩

end AlgebraicGeometry.Scheme.Normalization.Curve
