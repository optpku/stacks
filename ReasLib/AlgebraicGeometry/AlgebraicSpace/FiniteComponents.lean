module

public import Mathlib.Data.List.TFAE
public import Mathlib.Topology.Irreducible
public import ReasLib.AlgebraicGeometry.Scheme.GenericPoints.FiniteComponents.Locality
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.EtaleLocal
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.QuasiCompact
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Etale
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Morphism.Etale
public import ReasLib.AlgebraicGeometry.Scheme.GenericPoints.Dimension
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.UniversalHomeomorphism
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Dimension.CodimensionZero

/-!
# Finite irreducible components on compact opens of algebraic spaces

An algebraic space has finitely many irreducible components on compact opens when some
(equivalently every) surjective étale scheme atlas has that scheme-level property, equivalently
when every quasi-compact étale algebraic space over it has finitely many codimension-0 points
and finitely many irreducible components on its space of points.
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry TopologicalSpace

noncomputable section

universe u

namespace AlgebraicGeometry.AlgebraicSpace

/-- Every quasi-compact algebraic space étale over `X` has finitely many codimension-`0`
points. -/
def finiteCodimZeroOnEtaleCompact {S : Scheme.{u}} (X : AlgebraicSpace S) : Prop :=
  ∀ {Y : AlgebraicSpace S} (f : Y ⟶ X),
    IsQuasiCompact Y → Etale f → (codimZeroPoints Y).Finite

/-- `finiteCodimZeroOnEtaleCompact X` means every quasi-compact étale `Y ⟶ X` has finitely
many codimension-`0` points. -/
theorem finiteCodimZeroOnEtaleCompact_iff {S : Scheme.{u}} (X : AlgebraicSpace S) :
    finiteCodimZeroOnEtaleCompact X ↔
      ∀ (Y : AlgebraicSpace S) (f : Y ⟶ X),
        IsQuasiCompact Y → Etale f → (codimZeroPoints Y).Finite := by
  constructor
  · intro h Y f
    exact h f
  · intro h Y f
    exact h Y f

namespace finiteCodimZeroOnEtaleCompact

/-- A quasi-compact étale morphism into a space satisfying `finiteCodimZeroOnEtaleCompact`
has finitely many codimension-`0` points on its source. -/
theorem apply {S : Scheme.{u}} {X Y : AlgebraicSpace S} (f : Y ⟶ X)
    (h : finiteCodimZeroOnEtaleCompact X) [IsQuasiCompact Y] [Etale f] :
    (codimZeroPoints Y).Finite :=
  h f inferInstance inferInstance

end finiteCodimZeroOnEtaleCompact

/-- Every quasi-compact algebraic space étale over `X` has finitely many irreducible
components on its space of points. -/
def finiteIrreducibleComponentsOnEtaleCompact {S : Scheme.{u}} (X : AlgebraicSpace S) : Prop :=
  ∀ {Y : AlgebraicSpace S} (f : Y ⟶ X),
    IsQuasiCompact Y → Etale f →
      ∀ (τ : TopologicalSpace (Points Y)),
        IsPointsTopology Y τ → (@irreducibleComponents (Points Y) τ).Finite

/-- `finiteIrreducibleComponentsOnEtaleCompact X` means every quasi-compact étale `Y ⟶ X`
has finitely many irreducible components in every canonical topology on `Points Y`. -/
theorem finiteIrreducibleComponentsOnEtaleCompact_iff {S : Scheme.{u}}
    (X : AlgebraicSpace S) :
    finiteIrreducibleComponentsOnEtaleCompact X ↔
      ∀ (Y : AlgebraicSpace S) (f : Y ⟶ X),
        IsQuasiCompact Y → Etale f →
          ∀ (τ : TopologicalSpace (Points Y)),
            IsPointsTopology Y τ → (@irreducibleComponents (Points Y) τ).Finite := by
  constructor
  · intro h Y f
    exact h f
  · intro h Y f
    exact h Y f

namespace finiteIrreducibleComponentsOnEtaleCompact

/-- A quasi-compact étale morphism into a space satisfying
`finiteIrreducibleComponentsOnEtaleCompact` has finitely many irreducible components on
the source space of points. -/
theorem apply {S : Scheme.{u}} {X Y : AlgebraicSpace S} (f : Y ⟶ X)
    (h : finiteIrreducibleComponentsOnEtaleCompact X) [IsQuasiCompact Y] [Etale f]
    {τ : TopologicalSpace (Points Y)} (hτ : IsPointsTopology Y τ) :
    (@irreducibleComponents (Points Y) τ).Finite :=
  h f inferInstance inferInstance _ hτ

end finiteIrreducibleComponentsOnEtaleCompact

/-- An algebraic space has finitely many irreducible components on compact opens if it
admits a representable étale locally-surjective atlas whose source scheme has finitely many
irreducible components on every quasi-compact open. -/
@[mk_iff]
class HasFiniteIrreducibleComponentsOnCompactOpens {S : Scheme.{u}}
    (X : AlgebraicSpace S) : Prop where
  /-- There is a representable étale locally-surjective atlas from a scheme with finitely
  many irreducible components on compact opens. -/
  exists_finiteComponents_etaleCover :
    existsSurjectiveEtale
      (fun U : Scheme.{u} ↦ Scheme.HasFiniteIrreducibleComponentsOnCompactOpens U) X

namespace HasFiniteIrreducibleComponentsOnCompactOpens

/-- An algebraic space with finitely many irreducible components on compact opens admits a
representable étale locally-surjective atlas from a scheme with that property. -/
theorem spec {S : Scheme.{u}} (X : AlgebraicSpace S)
    [HasFiniteIrreducibleComponentsOnCompactOpens X] :
    existsSurjectiveEtale
      (fun U : Scheme.{u} ↦ Scheme.HasFiniteIrreducibleComponentsOnCompactOpens U) X :=
  HasFiniteIrreducibleComponentsOnCompactOpens.exists_finiteComponents_etaleCover

/-- A representable étale locally-surjective atlas from a scheme with finitely many
irreducible components on compact opens witnesses the algebraic-space property. -/
theorem of {S : Scheme.{u}} {X : AlgebraicSpace S}
    (h : existsSurjectiveEtale
      (fun U : Scheme.{u} ↦ Scheme.HasFiniteIrreducibleComponentsOnCompactOpens U) X) :
    HasFiniteIrreducibleComponentsOnCompactOpens X :=
  ⟨h⟩

/-- An algebraic space has finitely many irreducible components on compact opens if and only
if every étale morphism from a scheme has that property on the source. -/
theorem iff_forallEtale {S : Scheme.{u}} (X : AlgebraicSpace S) :
    HasFiniteIrreducibleComponentsOnCompactOpens X ↔
      forallEtale
        (fun U : Scheme.{u} ↦ Scheme.HasFiniteIrreducibleComponentsOnCompactOpens U) X := by
  constructor
  · rintro ⟨h⟩
    exact (existsSurjectiveEtale_iff_forallEtale _ X).mp h
  · intro h
    exact ⟨(existsSurjectiveEtale_iff_forallEtale _ X).mpr h⟩

/-- On a compact scheme the compact-open finiteness condition implies global finiteness. -/
private theorem finite_components_of_compact (U : Scheme.{u}) [CompactSpace U]
    [Scheme.HasFiniteIrreducibleComponentsOnCompactOpens U] :
    (irreducibleComponents U).Finite := by
  let K : CompactOpens U := ⟨⟨Set.univ, isCompact_univ⟩, isOpen_univ⟩
  have hK := Scheme.HasFiniteIrreducibleComponentsOnCompactOpens.finite_irreducibleComponents K
  let e := Homeomorph.Set.univ U
  let E := irreducibleComponentsEquivOfIsPreirreducibleFiber e e.continuous e.isOpenMap
    (fun _ ↦ (Set.subsingleton_singleton.preimage e.injective).isPreirreducible) e.surjective
  exact @Finite.of_injective _ _ hK E E.injective

/-- The compact étale scheme tests recover the condition on every compact open of a chart. -/
private theorem of_compact_scheme_tests {S : Scheme.{u}} (X : AlgebraicSpace S)
    (h : ∀ (U : Over S) (a : ofOver U ⟶ X),
      (MorphismProperty.over (@AlgebraicGeometry.Etale)).presheaf a →
      CompactSpace U.left → (irreducibleComponents U.left).Finite) :
    HasFiniteIrreducibleComponentsOnCompactOpens X := by
  apply (iff_forallEtale X).mpr
  intro U a ha
  constructor
  intro K
  let V : Over S := Over.mk ((Scheme.Opens.ι (X := U.left) K.toOpens) ≫ U.hom)
  let i : V ⟶ U := Over.homMk (Scheme.Opens.ι (X := U.left) K.toOpens)
  have hi := (representedEtale_ofOverMap_iff i).mpr (by
    change AlgebraicGeometry.Etale (Scheme.Opens.ι (X := U.left) K.toOpens)
    infer_instance)
  have hc : (MorphismProperty.over (@AlgebraicGeometry.Etale)).presheaf
      (ofOverMap i ≫ a) := by
    letI : (MorphismProperty.over (@AlgebraicGeometry.Etale) (X := S)).IsStableUnderComposition :=
      { comp_mem f g hf hg := by
          letI : AlgebraicGeometry.Etale f.left := hf
          letI : AlgebraicGeometry.Etale g.left := hg
          exact inferInstanceAs (AlgebraicGeometry.Etale (f.left ≫ g.left)) }
    exact MorphismProperty.comp_mem _ _ _ hi ha
  exact h V (ofOverMap i ≫ a) hc (isCompact_iff_compactSpace.mp K.isCompact)

/-- A continuous surjection sends a finite irreducible closed cover to such a cover. -/
private theorem finite_components_of_surjective {A B : Type*}
    [TopologicalSpace A] [TopologicalSpace B] (f : A → B)
    (hc : Continuous f) (hs : Function.Surjective f)
    (hA : (irreducibleComponents A).Finite) : (irreducibleComponents B).Finite := by
  classical
  let F : Set A → Set B := fun Z ↦ closure (f '' Z)
  have hF := hA.image F
  apply hF.subset
  intro Z hZ
  have hcover : Z ⊆ ⋃₀ (F '' irreducibleComponents A) := by
    intro y _
    obtain ⟨x, rfl⟩ := hs y
    exact Set.mem_sUnion.mpr ⟨F (irreducibleComponent x),
      ⟨irreducibleComponent x, irreducibleComponent_mem_irreducibleComponents x, rfl⟩,
      subset_closure ⟨x, mem_irreducibleComponent, rfl⟩⟩
  obtain ⟨W, hW, hZW⟩ := isIrreducible_iff_sUnion_isClosed.mp hZ.1 hF.toFinset
    (fun W hW ↦ by
      obtain ⟨V, hV, rfl⟩ := hF.mem_toFinset.mp hW
      exact isClosed_closure) (by simpa using hcover)
  have hW' := hF.mem_toFinset.mp hW
  obtain ⟨V, hV, rfl⟩ := hW'
  have heq : Z = F V := Set.Subset.antisymm hZW
    (hZ.2 (hV.1.image f hc.continuousOn).closure hZW)
  exact heq.symm ▸ hF.mem_toFinset.mp hW

/-- An algebraic space has finitely many irreducible components on compact opens if and only
if every quasi-compact étale algebraic space over it has finitely many codimension-`0`
points. -/
theorem iff_finiteCodimZeroOnEtaleCompact {S : Scheme.{u}} (X : AlgebraicSpace S) :
    HasFiniteIrreducibleComponentsOnCompactOpens X ↔ finiteCodimZeroOnEtaleCompact X := by
  constructor
  · intro h Y f hY hf
    obtain ⟨U, a, ha, hs, hU⟩ := hY.exists_compact_etaleCover
    letI := hf
    letI := hU
    letI := (iff_forallEtale X).mp h U (a ≫ f) (hf.of_etale a ha)
    have hfinite := _root_.genericPoints.finite (finite_components_of_compact U.left)
    apply (hfinite.image (Points.mapOfOver a)).subset
    intro y hy
    obtain ⟨u, rfl⟩ := (Points.isOpenQuotientMap_mapOfOver a ha hs).surjective y
    refine ⟨u, ?_, rfl⟩
    apply (Scheme.mem_genericPoints_iff_ringKrullDim_stalk_eq_zero u).mpr
    rw [← localRingDimAt_eq_ringKrullDim_stalk a ha u rfl]
    exact hy
  · intro h
    apply of_compact_scheme_tests X
    intro U a ha hU
    letI := hU
    have hf : Etale a := etale_of_representedProperty a ha
    have hfin := h a inferInstance hf
    have hg : (_root_.genericPoints U.left).Finite := by
      apply (hfin.preimage (ofOver.pointsEquiv U).injective.injOn).subset
      intro u hu
      change localRingDimAt (ofOver.pointsEquiv U u) = 0
      rw [localRingDimAt_ofOver]
      exact (Scheme.mem_genericPoints_iff_ringKrullDim_stalk_eq_zero u).mp hu
    exact @Finite.of_injective _ _ hg (_root_.genericPoints.equiv (α := U.left)).symm
      (_root_.genericPoints.equiv (α := U.left)).symm.injective

/-- An algebraic space has finitely many irreducible components on compact opens if and only
if every quasi-compact étale algebraic space over it has finitely many irreducible
components on its space of points. -/
theorem iff_finiteIrreducibleComponentsOnEtaleCompact {S : Scheme.{u}}
    (X : AlgebraicSpace S) :
    HasFiniteIrreducibleComponentsOnCompactOpens X ↔
      finiteIrreducibleComponentsOnEtaleCompact X := by
  constructor
  · intro h Y f hY hf τ hτ
    obtain ⟨U, a, ha, hs, hU⟩ := hY.exists_compact_etaleCover
    letI := hU
    letI := (iff_forallEtale X).mp h U (a ≫ f) (hf.of_etale a ha)
    have hq := hτ U a ha hs
    letI : TopologicalSpace (Points Y) := τ
    exact finite_components_of_surjective _ hq.continuous hq.surjective
      (finite_components_of_compact U.left)
  · intro h
    apply of_compact_scheme_tests X
    intro U a ha hU
    letI := hU
    have hτ : IsPointsTopology (ofOver U) (inferInstance : TopologicalSpace (Points (ofOver U))) := by
      rw [ofOver.pointsEquiv_eq_coinduced]
      exact isPointsTopology_ofOver U
    have hfin := h a inferInstance (etale_of_representedProperty a ha) _ hτ
    let e := ofOver.pointsHomeomorph U
    let E := irreducibleComponentsEquivOfIsPreirreducibleFiber e e.continuous e.isOpenMap
      (fun _ ↦ (Set.subsingleton_singleton.preimage e.injective).isPreirreducible) e.surjective
    exact @Finite.of_injective _ _ hfin E.symm E.symm.injective

end HasFiniteIrreducibleComponentsOnCompactOpens

/-- A scheme over `S` with finitely many irreducible components on compact opens, viewed as
an algebraic space, has that property. -/
instance instHasFiniteIrreducibleComponentsOnCompactOpens_ofOver {S : Scheme.{u}}
    (T : Over S) [Scheme.HasFiniteIrreducibleComponentsOnCompactOpens T.left] :
    HasFiniteIrreducibleComponentsOnCompactOpens (ofOver T) where
  exists_finiteComponents_etaleCover :=
    existsSurjectiveEtale.of (𝟙 (ofOver T)) (ofOver_id_presheaf_etale T)
      (ofOver_id_locallySurjective T) inferInstance

namespace HasFiniteIrreducibleComponentsOnCompactOpens

/-- Let `S` be a scheme and let `X` be an algebraic space over `S`. The
following are equivalent: there is a surjective étale morphism `U ⟶ X` from a scheme such
that every quasi-compact open of `U` has finitely many irreducible components; for every
scheme `U` and every étale morphism `U ⟶ X` every quasi-compact open of `U` has finitely
many irreducible components; for every quasi-compact algebraic space `Y` étale over `X` the
set of codimension-`0` points of `Y` is finite; and for every quasi-compact algebraic space
`Y` étale over `X` the space `Points Y` has finitely many irreducible components. -/
theorem tfae {S : Scheme.{u}} (X : AlgebraicSpace S) :
    List.TFAE
      [existsSurjectiveEtale
          (fun U : Scheme.{u} ↦ Scheme.HasFiniteIrreducibleComponentsOnCompactOpens U) X,
        forallEtale
          (fun U : Scheme.{u} ↦ Scheme.HasFiniteIrreducibleComponentsOnCompactOpens U) X,
        finiteCodimZeroOnEtaleCompact X,
        finiteIrreducibleComponentsOnEtaleCompact X] := by
  apply List.tfae_of_forall (HasFiniteIrreducibleComponentsOnCompactOpens X)
  intro p hp
  simp only [List.mem_cons] at hp
  rcases hp with rfl | rfl | rfl | rfl | h
  · exact ⟨fun h ↦ ⟨h⟩, fun h ↦ h.exists_finiteComponents_etaleCover⟩
  · exact (iff_forallEtale X).symm
  · exact (iff_finiteCodimZeroOnEtaleCompact X).symm
  · exact (iff_finiteIrreducibleComponentsOnEtaleCompact X).symm
  · cases h

/-- If `X` is representable by a scheme `T` over `S`, then
`HasFiniteIrreducibleComponentsOnCompactOpens (ofOver T)` if and only if every
quasi-compact open of `T.left` has finitely many irreducible components. -/
theorem ofOver_iff {S : Scheme.{u}} (T : Over S) :
    HasFiniteIrreducibleComponentsOnCompactOpens (ofOver T) ↔
      Scheme.HasFiniteIrreducibleComponentsOnCompactOpens T.left := by
  constructor
  · rintro ⟨h⟩
    exact (existsSurjectiveEtale_ofOver _ T).mp h
  · intro h
    exact ⟨(existsSurjectiveEtale_ofOver _ T).mpr h⟩

end HasFiniteIrreducibleComponentsOnCompactOpens

end AlgebraicGeometry.AlgebraicSpace
