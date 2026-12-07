module

public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Affine
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Affine.Diagonal
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Affine.Locality
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Affine.Fpqc
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Cover.Fpqc.Comparison
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Affine.Qcqs
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Separation.AbsoluteAffineDiagonal
public import ReasLib.AlgebraicGeometry.GroupoidsOver.Morphism.Affine
public import ReasLib.AlgebraicGeometry.GroupoidsOver.Representable.Equivalence
public import ReasLib.AlgebraicGeometry.AlgebraicStack.Morphism.QuasiCompact.Representable
public import ReasLib.AlgebraicGeometry.AlgebraicStack.Morphism.QuasiCompact.Surjective
public import ReasLib.AlgebraicGeometry.AlgebraicStack.Moduli
public import ReasLib.AlgebraicGeometry.AlgebraicStack.WellNighAffine
public import ReasLib.AlgebraicGeometry.AlgebraicStack.WellNighAffine.Presentation
public import ReasLib.AlgebraicGeometry.AlgebraicStack.Separation.Comparison
public import ReasLib.AlgebraicGeometry.AlgebraicStack.Monomorphism
public import ReasLib.AlgebraicGeometry.AlgebraicStack.Separation
public import ReasLib.AlgebraicGeometry.AlgebraicStack.Morphism.QuasiCompact
public import ReasLib.AlgebraicGeometry.AlgebraicStack.UniversalHomeomorphism
public import ReasLib.AlgebraicGeometry.AlgebraicStack.Etale
public import ReasLib.AlgebraicGeometry.AlgebraicStack.AutomorphismGroup
public import ReasLib.CategoryTheory.Bicategory.Limits.PseudoPullback.PseudoCone.Bilimit

/-!
# Uniform categorical moduli spaces of well-nigh affine stacks

A well-nigh affine algebraic stack admits a uniform categorical moduli space in
the category of affine schemes. This moduli morphism also satisfies the uniform
categorical universal property for all algebraic spaces and is separated,
quasi-compact, and a universal homeomorphism.
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry
open Bicategory
open scoped Bicategory

noncomputable section

universe u

namespace AlgebraicGeometry.AlgebraicStack.IsWellNighAffine

/-- A well-nigh affine algebraic stack admits a uniform categorical moduli space
in the category of affine schemes. -/
@[stacks 0DUP]
theorem exists_isUniformCategoricalModuliSpaceIn_isAffine
    {S : Scheme.{u}} (X : GroupoidsOver S) [AlgebraicStack X]
    [IsWellNighAffine X] :
    ∃ (M : AlgebraicSpace S) (f : X ⟶ M.toGroupoids),
      IsUniformCategoricalModuliSpaceIn AlgebraicSpace.IsAffine f :=
  sorry

/-- A uniform categorical moduli morphism from a well-nigh affine algebraic
stack to an affine algebraic space is separated. -/
@[stacks 0DUP, instance]
instance instSeparated {S : Scheme.{u}} {X : GroupoidsOver S}
    [AlgebraicStack X] [IsWellNighAffine X] {M : AlgebraicSpace S}
    (f : X ⟶ M.toGroupoids)
    [IsUniformCategoricalModuliSpaceIn AlgebraicSpace.IsAffine f] :
    Separated f := by
  apply Separated.of_isSeparatedOver f
  let d := FiberedCategoryOver.Groupoids.diagonal.{u + 1, u, u + 1} M.toGroupoids
  letI : M.toGroupoids.p.Faithful := by
    change ((CategoryOfElements.π M.functorOfPoints).leftOp).Faithful
    infer_instance
  have hd : Nonempty
      (FiberedCategoryOver.Groupoids.toBasedFunctor d).FullyFaithful := by
    refine ⟨{ preimage := fun φ ↦ BasedCategory.PseudoPullback.fstMap φ
              map_preimage := ?_
              preimage_map := fun _ ↦ rfl }⟩
    intro x y φ
    apply BasedCategory.PseudoPullback.hom_ext
    · rfl
    · change BasedCategory.PseudoPullback.fstMap φ =
        BasedCategory.PseudoPullback.sndMap φ
      apply M.toGroupoids.p.map_injective
      letI := BasedCategory.PseudoPullback.fstMap.isHomLift φ
      letI := BasedCategory.PseudoPullback.sndMap.isHomLift φ
      exact (IsHomLift.fac' M.toGroupoids.p
        (BasedCategory.PseudoPullback.baseMap φ)
        (BasedCategory.PseudoPullback.fstMap φ)).trans
          (IsHomLift.fac' M.toGroupoids.p
            (BasedCategory.PseudoPullback.baseMap φ)
            (BasedCategory.PseudoPullback.sndMap φ)).symm
  letI : Groupoids.Hom.Mono d := Groupoids.Hom.Mono.of_fullyFaithful hd
  intro U y F p hp
  letI := Groupoids.Hom.Mono.spec d y hp
  exact AlgebraicSpace.Separated.of_mono p

/-- A uniform categorical moduli morphism from a well-nigh affine algebraic
stack to an affine algebraic space is quasi-compact. -/
@[stacks 0DUP, instance]
instance instQuasiCompact {S : Scheme.{u}} {X : GroupoidsOver S}
    [AlgebraicStack X] [IsWellNighAffine X] {M : AlgebraicSpace S}
    (f : X ⟶ M.toGroupoids)
    [IsUniformCategoricalModuliSpaceIn AlgebraicSpace.IsAffine f] :
    QuasiCompact f := by
  obtain ⟨U, p, hU, hp, _, _, _⟩ := IsWellNighAffine.exists_affine_atlas (X := X)
  letI := hU
  letI := hp
  letI : AlgebraicSpace.IsAffine M :=
    IsUniformCategoricalModuliSpaceIn.obj_Y (f := f)
  let eU := (AlgebraicSpace.ofOverSliceEquiv U).symm
  let eM := (Bicategory.Equivalence.OnHom.id M.toGroupoids).toEquivalence
  let a := AlgebraicSpace.toGroupoids.recover eU eM (p ≫ f)
  have hd := AlgebraicSpace.IsAbsolutelyAffineDiagonal.isAffineHom_diag_extendBase
    (X := M)
  let Y := AlgebraicSpace.extendBaseTerminal M
  let d : Y ⟶ AlgebraicSpace.product Y Y :=
    AlgebraicSpace.productLift (𝟙 Y) (𝟙 Y)
  letI : AlgebraicSpace.Affine d :=
    (AlgebraicSpace.Affine.iff_representableAffine d).mpr ⟨hd.1, hd⟩
  let e := (AlgebraicSpace.product_isLimit Y Y).conePointUniqueUpToIso
    (Limits.limit.isLimit (Limits.pair Y Y))
  have he : d ≫ e.hom = Limits.prod.lift (𝟙 Y) (𝟙 Y) :=
    (AlgebraicSpace.product_isLimit Y Y).lift_comp_conePointUniqueUpToIso_hom
      (r := Limits.BinaryFan.mk (𝟙 Y) (𝟙 Y))
      (Limits.limit.isLimit (Limits.pair Y Y))
  letI : AlgebraicSpace.Affine (Limits.prod.lift (𝟙 Y) (𝟙 Y)) :=
    he ▸ (inferInstance : AlgebraicSpace.Affine (d ≫ e.hom))
  letI : AlgebraicSpace.Affine a :=
    AlgebraicSpace.Affine.of_isAffine_of_affineDiagonal a
  obtain ⟨sq⟩ := AlgebraicSpace.toGroupoids.InducesHom.recover eU eM (p ≫ f)
  have hr := Groupoids.Hom.Affine.relativelyRepresentable
    (AlgebraicSpace.toGroupoids.map a)
  have hr' := (relativelyRepresentableByAlgebraicSpaces.iff_of_equivalence
    eU eM (AlgebraicSpace.toGroupoids.map a) (p ≫ f) sq.symm).mp hr
  letI : MorphismProperty.IsLocalAtTarget (@AlgebraicSpace.Affine S)
      (AlgebraicSpace.fppfPrecoverage S) :=
    MorphismProperty.IsLocalAtTarget.of_le (L := AlgebraicSpace.fpqcPrecoverage S) (by
      intro Y R hR
      obtain ⟨𝒰, rfl⟩ := R.exists_eq_preZeroHypercover
      exact (AlgebraicSpace.ofArrows_mem_fpqcPrecoverage_iff 𝒰.f).mpr
        (AlgebraicSpace.fpqcCovering_of_fppfCovering
          ((AlgebraicSpace.fppfCovering_iff_mem_precoverage 𝒰.X 𝒰.f).mpr hR)))
  have ha := (Groupoids.Hom.has.iff_of_equivalence (@AlgebraicSpace.Affine S)
    eU eM (AlgebraicSpace.toGroupoids.map a) (p ≫ f) sq.symm hr).mp
      (Groupoids.Hom.Affine.has_affine (AlgebraicSpace.toGroupoids.map a))
  letI : QuasiCompact (p ≫ f) := (Groupoids.Hom.has_quasiCompact_iff hr').mp
    (fun _ y F q hq ↦ by
      letI := ha y F q hq
      infer_instance)
  exact QuasiCompact.of_comp_surjective p f

/-- A uniform categorical moduli morphism from a well-nigh affine algebraic
stack to an affine algebraic space is a universal homeomorphism. -/
@[stacks 0DUP, instance]
instance instUniversalHomeomorphism {S : Scheme.{u}} {X : GroupoidsOver S}
    [AlgebraicStack X] [IsWellNighAffine X] {M : AlgebraicSpace S}
    (f : X ⟶ M.toGroupoids)
    [IsUniformCategoricalModuliSpaceIn AlgebraicSpace.IsAffine f] :
    UniversalHomeomorphism f :=
  sorry

/-- A uniform categorical moduli morphism in the category of affine schemes
from a well-nigh affine algebraic stack is a uniform categorical moduli morphism
for all algebraic spaces. -/
@[stacks 0DUR, instance]
instance instIsUniformCategoricalModuliSpace {S : Scheme.{u}} {X : GroupoidsOver S}
    [AlgebraicStack X] [IsWellNighAffine X] {M : AlgebraicSpace S}
    (f : X ⟶ M.toGroupoids)
    [IsUniformCategoricalModuliSpaceIn AlgebraicSpace.IsAffine f] :
    IsUniformCategoricalModuliSpace f :=
  sorry

/-- An étale morphism between well-nigh affine algebraic stacks that induces
isomorphisms on automorphism groups at every point induces an étale morphism
between their affine uniform categorical moduli spaces, and the resulting
square is 2-cartesian. -/
@[stacks 0DUQ]
theorem exists_cartesian_etale_moduliSpace
    {S : Scheme.{u}} {X X' : GroupoidsOver S}
    [AlgebraicStack X] [AlgebraicStack X']
    [IsWellNighAffine X] [IsWellNighAffine X']
    (h : X' ⟶ X) [Etale h]
    (h_isoAt : ∀ x : |X'|, automorphismGroup.IsIsoAt h x)
    {M : AlgebraicSpace S} (f : X ⟶ M.toGroupoids)
    [IsUniformCategoricalModuliSpaceIn (@AlgebraicSpace.IsAffine S) f] :
    ∃ (M' : AlgebraicSpace S) (f' : X' ⟶ M'.toGroupoids) (g : M' ⟶ M)
      (α : h ≫ f ≅ f' ≫ AlgebraicSpace.toGroupoids.map g),
      IsUniformCategoricalModuliSpaceIn (@AlgebraicSpace.IsAffine S) f' ∧
        AlgebraicSpace.Etale g ∧
          (PseudoPullbackCone.mk f (AlgebraicSpace.toGroupoids.map g)
            X' h f' α).IsBilimit :=
  sorry

end AlgebraicGeometry.AlgebraicStack.IsWellNighAffine
