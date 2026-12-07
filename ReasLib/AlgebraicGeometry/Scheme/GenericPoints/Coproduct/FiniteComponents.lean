module

public import ReasLib.AlgebraicGeometry.Scheme.GenericPoints.FiniteComponents
public import ReasLib.AlgebraicGeometry.Scheme.GenericPoints.Normalization
import Mathlib.Tactic.CrossRefAttribute

/-!
# Normalization from finite generic components

This leaf supplies the generic-point normalization prerequisites implied by
finite irreducible components on compact opens.  It is deliberately separate
from consequences about normalization fibers.
-/

@[expose] public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace
open scoped AlgebraicGeometry

universe u

namespace AlgebraicGeometry.GenericPointCoproduct.FiniteComponents

private theorem finiteGenericPointsIn (X : Scheme.{u}) [Scheme.HasFiniteIrreducibleComponentsOnCompactOpens X]
    (U : CompactOpens X) : Finite {η : genericPoints X // η.1 ∈ U} := by
  let j : {η : genericPoints X // η.1 ∈ U} → genericPoints U := fun η ↦
    ⟨⟨η.1.1, η.2⟩, by
      let f : U → X := Subtype.val
      have hf : Topology.IsOpenEmbedding f := U.isOpen.isOpenEmbedding_subtypeVal
      have hpre := preimage_mem_irreducibleComponents η.1.2 hf
        ⟨η.1.1, subset_closure (Set.mem_singleton _), ⟨⟨η.1.1, η.2⟩, rfl⟩⟩
      change closure ({(⟨η.1.1, η.2⟩ : U)} : Set U) ∈ irreducibleComponents U
      convert hpre using 1
      rw [hf.isOpenMap.preimage_closure_eq_closure_preimage hf.continuous]
      congr 1
      ext z
      simp [f, Subtype.ext_iff]⟩
  haveI : Finite (genericPoints U) := genericPoints.finite
    (Scheme.HasFiniteIrreducibleComponentsOnCompactOpens.finite_irreducibleComponents U)
  exact Finite.of_injective j fun a b h ↦ Subtype.ext (Subtype.ext (congrArg
    (fun z : genericPoints U ↦ (z.1 : X)) h))


/-- Finite irreducible components on compact opens make the generic-point
residue-field coproduct map quasi-compact. -/
@[stacks 035P]
instance genericPointsQuasiCompact (X : Scheme.{u})
    [Scheme.HasFiniteIrreducibleComponentsOnCompactOpens X] :
    QuasiCompact (genericPointSpectrumCoproductTo X) := by
  constructor
  intro U hU hcU
  let V : CompactOpens X := ⟨⟨U, hcU⟩, hU⟩
  let f := fun η : genericPoints X ↦ Spec (X.residueField η.1)
  have point_eq (p : Σ η, f η) :
      genericPointSpectrumCoproductTo X (sigmaMk f p) = p.1.1 := by
    rcases p with ⟨η, z⟩
    rw [sigmaMk_mk]
    change (Limits.Sigma.ι f η ≫ genericPointSpectrumCoproductTo X) z = η.1
    rw [genericPointSpectrumCoproductTo_ι]
    exact X.fromSpecResidueField_apply _ _
  letI : Finite {η : genericPoints X // η.1 ∈ V} := finiteGenericPointsIn X V
  let j : {y : genericPointSpectrumCoproduct X //
      genericPointSpectrumCoproductTo X y ∈ U} → {η : genericPoints X // η.1 ∈ V} :=
    fun y ↦ ⟨((sigmaMk f).symm y.1).1, by
      have h := point_eq ((sigmaMk f).symm y.1)
      rw [(sigmaMk f).apply_symm_apply] at h
      change ((sigmaMk f).symm y.1).1.1 ∈ U
      rw [← h]
      exact y.2⟩
  have hj : Function.Injective j := by
    intro a b hab
    apply Subtype.ext
    apply (sigmaMk f).symm.injective
    apply Sigma.ext (congrArg Subtype.val hab)
    exact Subsingleton.helim (congrArg (fun η ↦ ↥(f η)) (congrArg Subtype.val hab)) _ _
  exact (@Set.toFinite _ _ (Finite.of_injective j hj)).isCompact

/-- Finite irreducible components on compact opens make the generic-point
residue-field coproduct map quasi-separated. -/
@[stacks 035P]
instance genericPointsQuasiSeparated (X : Scheme.{u})
    [Scheme.HasFiniteIrreducibleComponentsOnCompactOpens X] :
    QuasiSeparated (genericPointSpectrumCoproductTo X) := by
  let f := fun η : genericPoints X ↦ Spec (X.residueField η.1)
  letI : DiscreteTopology (genericPointSpectrumCoproduct X) :=
    (sigmaMk f).discreteTopology
  infer_instance

end AlgebraicGeometry.GenericPointCoproduct.FiniteComponents
