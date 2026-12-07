module

public import ReasLib.AlgebraicGeometry.Scheme.Algebraic
public import ReasLib.AlgebraicGeometry.Scheme.Normal.Nagata.Affine
public import ReasLib.AlgebraicGeometry.Scheme.Normal.Nagata.FiniteType
public import ReasLib.AlgebraicGeometry.Scheme.Normalization.IrreducibleComponents
public import ReasLib.AlgebraicGeometry.Scheme.Normalization.Nagata
public import ReasLib.AlgebraicGeometry.Scheme.OverField.Normalization.GenericPoints
public import ReasLib.AlgebraicGeometry.Scheme.Variety
public import ReasLib.RingTheory.Normal.Nagata.Field

/-!
# Normalization of schemes locally of finite type over a field

This module packages absolute normalization as a scheme over the same field and records its
finiteness, component decomposition, and preservation properties.
-/

@[expose] public section

open AlgebraicGeometry CategoryTheory Limits TopologicalSpace
open scoped AlgebraicGeometry

noncomputable section

universe u

namespace AlgebraicGeometry.SchemeOverField

variable {k : Type u} [Field k]

/-- The normalization of a scheme over a field, with structure morphism induced through the
normalization morphism. -/
noncomputable def normalization
    (X : SchemeOverField k) [LocallyOfFiniteType X.hom]
    [QuasiCompact (genericPointSpectrumCoproductTo X.left)]
    [QuasiSeparated (genericPointSpectrumCoproductTo X.left)] : SchemeOverField k :=
  Over.mk (X.left.normalizationTo ≫ X.hom)

namespace Normalization

/-- A scheme locally of finite type over a field is a Nagata scheme. -/
instance instNagata (X : SchemeOverField k) [LocallyOfFiniteType X.hom] :
    Scheme.Nagata X.left := by
  apply Scheme.nagata_of_locallyOfFiniteType X.hom

/-- The normalization morphism of a scheme locally of finite type over a field is finite. -/
instance instIsFiniteNormalizationTo
    (X : SchemeOverField k) [LocallyOfFiniteType X.hom] :
    IsFinite X.left.normalizationTo := by
  letI : Scheme.Nagata X.left := instNagata X
  exact Scheme.isFinite_normalizationTo_of_nagata X.left

/-- The normalization morphism of a scheme locally of finite type over a field is dominant. -/
instance instIsDominantNormalizationTo
    (X : SchemeOverField k) [LocallyOfFiniteType X.hom] :
    IsDominant X.left.normalizationTo := by
  letI : Surjective X.left.normalizationTo := Scheme.Normalization.surjective X.left
  infer_instance

/-- The normalization of a reduced irreducible-component subscheme, equipped with its canonical
structure morphism to the base field. -/
noncomputable def irreducibleComponentNormalization
    (X : SchemeOverField k) (Z : irreducibleComponents X.left)
    [QuasiCompact (genericPointSpectrumCoproductTo
      (X.left.irreducibleComponentSubscheme Z))]
    [QuasiSeparated (genericPointSpectrumCoproductTo
      (X.left.irreducibleComponentSubscheme Z))] : SchemeOverField k :=
  Over.mk (((X.left.irreducibleComponentSubscheme Z).normalizationTo ≫
    X.left.irreducibleComponentSubschemeι Z) ≫ X.hom)

/-- The normalization is the coproduct of the normalizations of its reduced irreducible-component
subschemes, compatibly with their canonical morphisms to the original scheme. -/
theorem normalizationIsoCoproductIrreducibleComponentNormalizations
    (X : SchemeOverField k) [LocallyOfFiniteType X.hom] :
    ∃ e :
        (∐ fun Z : irreducibleComponents X.left ↦
          (irreducibleComponentNormalization X Z).left) ≅
            X.left.normalization,
      Limits.Sigma.desc (fun Z : irreducibleComponents X.left ↦
          (X.left.irreducibleComponentSubscheme Z).normalizationTo ≫
            X.left.irreducibleComponentSubschemeι Z) =
        e.hom ≫ X.left.normalizationTo := by
  obtain ⟨e, he⟩ :=
    Scheme.normalizationIsoCoproductIrreducibleComponentNormalizations X.left
  exact ⟨e, he⟩

/-- Each normalized reduced irreducible-component subscheme is normal. -/
theorem isNormal_irreducibleComponentNormalization
    (X : SchemeOverField k) [LocallyOfFiniteType X.hom]
    (Z : irreducibleComponents X.left) :
    Scheme.isNormal (irreducibleComponentNormalization X Z).left := by
  change (X.left.irreducibleComponentSubscheme Z).normalization.isNormal
  exact Scheme.HasPairwiseDisjointOpenCoverByNormalIntegral.isNormal
    (Scheme.Normalization.cover (X.left.irreducibleComponentSubscheme Z))

private theorem irreducibleSpace_normalization_of_irreducible
    (Y : Scheme.{u}) [IrreducibleSpace Y]
    [QuasiCompact (genericPointSpectrumCoproductTo Y)]
    [QuasiSeparated (genericPointSpectrumCoproductTo Y)] :
    IrreducibleSpace Y.normalization := by
  let f : genericPointSpectrumCoproduct Y ⟶ Y := genericPointSpectrumCoproductTo Y
  letI : Subsingleton (genericPoints Y) := by
    rw [genericPoints_eq_singleton]
    infer_instance
  let η : genericPoints Y :=
    ⟨genericPoint Y, by
      rw [genericPoints_eq_singleton]
      exact Set.mem_singleton _⟩
  let g : Spec (Y.residueField η.1) ⟶ genericPointSpectrumCoproduct Y :=
    Limits.Sigma.ι (fun ξ : genericPoints Y ↦ Spec (Y.residueField ξ.1)) η
  have hg : Function.Surjective g.base := by
    intro x
    obtain ⟨⟨ξ, p⟩, rfl⟩ :=
      (sigmaMk (fun ξ : genericPoints Y ↦ Spec (Y.residueField ξ.1))).surjective x
    have hξ : ξ = η := Subsingleton.elim _ _
    subst ξ
    refine ⟨p, ?_⟩
    change (Limits.Sigma.ι (fun ξ : genericPoints Y ↦ Spec (Y.residueField ξ.1)) η) p = _
    rw [sigmaMk_mk]
  letI : IrreducibleSpace (genericPointSpectrumCoproduct Y) :=
    Function.Surjective.irreducibleSpace g.continuous hg
  let hred : IsReduced (genericPointSpectrumCoproduct Y) := by
    let q := fun ξ : genericPoints Y ↦ Spec (Y.residueField ξ.1)
    haveI (i : (sigmaOpenCover q).I₀) : IsReduced ((sigmaOpenCover q).X i) := by
      change IsReduced (Spec (Y.residueField i.1))
      infer_instance
    exact IsReduced.of_openCover _ (sigmaOpenCover q)
  letI : IsReduced (genericPointSpectrumCoproduct Y) := hred
  letI : IsIntegral (genericPointSpectrumCoproduct Y) :=
    isIntegral_of_irreducibleSpace_of_isReduced _
  letI : IsIntegral f.normalization := Scheme.Hom.instIsIntegralNormalization f
  change IrreducibleSpace f.normalization
  infer_instance

/-- Each normalized reduced irreducible-component subscheme is irreducible. -/
instance instIrreducibleSpaceIrreducibleComponentNormalization
    (X : SchemeOverField k) [LocallyOfFiniteType X.hom]
    (Z : irreducibleComponents X.left) :
    IrreducibleSpace (irreducibleComponentNormalization X Z).left := by
  change IrreducibleSpace
    (X.left.irreducibleComponentSubscheme Z).normalization
  exact irreducibleSpace_normalization_of_irreducible
    (X.left.irreducibleComponentSubscheme Z)

/-- The normalization of a locally algebraic scheme over a field is locally algebraic. -/
instance instLocallyAlgebraicNormalization
    (X : SchemeOverField k) [LocallyAlgebraic X] :
    LocallyAlgebraic (SchemeOverField.normalization X) := by
  change LocallyOfFiniteType (X.left.normalizationTo ≫ X.hom)
  infer_instance

/-- The normalization of an algebraic scheme over a field is algebraic. -/
instance instAlgebraicNormalization
    (X : SchemeOverField k) [Algebraic X] :
    Algebraic (SchemeOverField.normalization X) := by
  change Scheme.Hom.FiniteType (X.left.normalizationTo ≫ X.hom)
  infer_instance

/-- Each normalized reduced irreducible-component subscheme of a locally algebraic scheme is
locally algebraic over the same field. -/
instance instLocallyAlgebraicIrreducibleComponentNormalization
    (X : SchemeOverField k) [LocallyAlgebraic X]
    (Z : irreducibleComponents X.left) :
    LocallyAlgebraic (irreducibleComponentNormalization X Z) := by
  let Y : SchemeOverField k :=
    Over.mk (X.left.irreducibleComponentSubschemeι Z ≫ X.hom)
  letI : LocallyOfFiniteType Y.hom :=
    IrreducibleComponent.instLocallyOfFiniteType X Z
  letI : IsFinite Y.left.normalizationTo := instIsFiniteNormalizationTo Y
  change LocallyOfFiniteType (Y.left.normalizationTo ≫ Y.hom)
  infer_instance

/-- The normalization morphism of a reduced algebraic scheme over a field is birational. -/
instance instIsBirationalNormalizationToOfIsReducedAlgebraic
    (X : SchemeOverField k) [Algebraic X] [IsReduced X.left] :
    IsBirational X.left.normalizationTo := by
  let hNoeth : IsNoetherian X.left := Algebraic.isNoetherian X
  letI : IsNoetherian X.left := hNoeth
  letI : Finite (irreducibleComponents X.left) :=
    finite_irreducibleComponents_of_isNoetherian.to_subtype
  exact Scheme.Normalization.isBirational_of_isReduced_finiteComponents X.left

/-- The normalization of a variety over a field is a variety over the same field. -/
instance instVarietyNormalization
    (X : SchemeOverField k) [Variety X] :
    Variety (SchemeOverField.normalization X) := by
  let hNoeth : IsNoetherian X.left := Algebraic.isNoetherian X
  letI : IsNoetherian X.left := hNoeth
  have hnormal : X.left.normalization.isNormal :=
    Scheme.HasPairwiseDisjointOpenCoverByNormalIntegral.isNormal
      (Scheme.Normalization.cover X.left)
  letI : IsReduced X.left.normalization := Scheme.isReduced_of_isNormal hnormal
  refine { toIsIntegral := ?_, toIsSeparated := ?_, toFiniteType := ?_ }
  · change IsIntegral X.left.normalization
    letI : IrreducibleSpace X.left.normalization :=
      irreducibleSpace_normalization_of_irreducible X.left
    exact isIntegral_of_irreducibleSpace_of_isReduced _
  · change IsSeparated (X.left.normalizationTo ≫ X.hom)
    infer_instance
  · change Scheme.Hom.FiniteType (X.left.normalizationTo ≫ X.hom)
    constructor <;> infer_instance

/-- The normalization morphism of a variety over a field is birational. -/
instance instIsBirationalNormalizationToOfVariety
    (X : SchemeOverField k) [Variety X] :
    IsBirational X.left.normalizationTo := by
  let hNoeth : IsNoetherian X.left := Algebraic.isNoetherian X
  letI : IsNoetherian X.left := hNoeth
  letI : Finite (irreducibleComponents X.left) :=
    finite_irreducibleComponents_of_isNoetherian.to_subtype
  exact Scheme.Normalization.isBirational_of_isReduced_finiteComponents X.left

end Normalization

end AlgebraicGeometry.SchemeOverField
