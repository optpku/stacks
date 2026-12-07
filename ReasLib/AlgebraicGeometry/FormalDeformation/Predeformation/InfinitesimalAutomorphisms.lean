module

public import Mathlib.Algebra.Group.Subgroup.Ker
public import Mathlib.CategoryTheory.Endomorphism
public import Mathlib.CategoryTheory.FiberedCategory.Cartesian
public import ReasLib.CategoryTheory.Fibered.Fiber.Isomorphism
public import ReasLib.CategoryTheory.Fibered.Groupoids.Bicategory
public import ReasLib.AlgebraicGeometry.FormalDeformation.Predeformation.DualNumber

/-!
# Infinitesimal automorphisms in a category fibered in groupoids over `Over S`

Given a cartesian pullback `x₀'` of a residue object `x₀` to `Spec(k[ε])`, the group
`Inf(ℱ_{𝒳, k, x₀})` is the equalizer subgroup of fibre automorphisms of `x₀'` that
become the identity after precomposition with the unique cartesian section
`x₀ ⟶ x₀'`. This coincides with the kernel of restriction `Aut x₀' →* Aut x₀`
along that section.
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry Functor

noncomputable section

universe u

namespace AlgebraicGeometry.GroupoidsOver.Predeformation

variable {S : Scheme.{u}} [IsLocallyNoetherian S]
variable {Λ k : Type u} [CommRing Λ] [IsNoetherianRing Λ] [Field k] [Algebra Λ k]
  [Module.Finite Λ k]
variable (openImmersion : Spec (CommRingCat.of Λ) ⟶ S) [IsOpenImmersion openImmersion]
variable (kToS : Spec (CommRingCat.of k) ⟶ S) [LocallyOfFiniteType kToS]
variable (h_factor : Spec.map (CommRingCat.ofHom (algebraMap Λ k)) ≫ openImmersion = kToS)
variable (X : FiberedCategoryOver.Groupoids.{u + 1, u, u + 1, u} (Over S))
variable (x0 : X.p.Fiber (Over.mk kToS))
variable (x0' : X.p.Fiber (specDualNumber openImmersion k))
variable (φ : Fiber.fiberInclusion.obj x0' ⟶ Fiber.fiberInclusion.obj x0)
variable [X.p.IsHomLift (specDualNumberToResidue openImmersion k kToS h_factor) φ]
variable [X.p.IsStronglyCartesian (specDualNumberToResidue openImmersion k kToS h_factor) φ]

/-- The unique section of a cartesian dual-number pullback, obtained from the strongly
cartesian universal property applied to the identity on `x0`. -/
noncomputable def pullbackSection :
    Fiber.fiberInclusion.obj x0 ⟶ Fiber.fiberInclusion.obj x0' :=
  IsStronglyCartesian.map X.p (specDualNumberToResidue openImmersion k kToS h_factor) φ
    (specDualNumberToResidue_comp openImmersion k kToS h_factor).symm
    (Fiber.fiberInclusion.map (𝟙 x0))

/-- The section of a dual-number pullback lies over `specOver_toResidue` of `dualNumber`. -/
instance pullbackSection_isHomLift :
    X.p.IsHomLift
      (specOver_toResidue openImmersion kToS h_factor (ArtinianLocalAlgCat.dualNumber Λ k))
      (pullbackSection openImmersion kToS h_factor X x0 x0' φ) :=
  IsStronglyCartesian.map_isHomLift X.p
    (specDualNumberToResidue openImmersion k kToS h_factor) φ
    (specDualNumberToResidue_comp openImmersion k kToS h_factor).symm
    (Fiber.fiberInclusion.map (𝟙 x0))

/-- The composite of the cartesian dual-number pullback with its section is the identity. -/
theorem pullbackSection_comp :
    pullbackSection openImmersion kToS h_factor X x0 x0' φ ≫ φ =
      𝟙 (Fiber.fiberInclusion.obj x0) :=
  by
    change IsStronglyCartesian.map X.p
      (specDualNumberToResidue openImmersion k kToS h_factor) φ
      (specDualNumberToResidue_comp openImmersion k kToS h_factor).symm
      (Fiber.fiberInclusion.map (𝟙 x0)) ≫ φ = _
    rw [IsStronglyCartesian.fac]
    simp

set_option backward.isDefEq.respectTransparency false in
/-- Conjugating a vertical arrow by the section gives a vertical arrow. -/
theorem pullbackSection_conjugate_isHomLift (f : x0' ⟶ x0') :
    X.p.IsHomLift (𝟙 (Over.mk kToS))
      (pullbackSection openImmersion kToS h_factor X x0 x0' φ ≫
        Fiber.fiberInclusion.map f ≫ φ) := by
  simpa only [specDualNumberToResidue_comp] using
    (IsHomLift.comp X.p
      (specOver_toResidue openImmersion kToS h_factor (ArtinianLocalAlgCat.dualNumber Λ k))
      (specDualNumberToResidue openImmersion k kToS h_factor)
      (pullbackSection openImmersion kToS h_factor X x0 x0' φ)
      (Fiber.fiberInclusion.map f ≫ φ))

set_option backward.isDefEq.respectTransparency false in
/-- Cartesian uniqueness lets a conjugated vertical arrow pass back through the section. -/
theorem pullbackSection_conjugate_comp (f : x0' ⟶ x0') :
    (pullbackSection openImmersion kToS h_factor X x0 x0' φ ≫
        Fiber.fiberInclusion.map f ≫ φ) ≫
        pullbackSection openImmersion kToS h_factor X x0 x0' φ =
      pullbackSection openImmersion kToS h_factor X x0 x0' φ ≫
        Fiber.fiberInclusion.map f := by
  letI := pullbackSection_conjugate_isHomLift openImmersion kToS h_factor X x0 x0' φ f
  refine IsStronglyCartesian.ext X.p
    (f := specDualNumberToResidue openImmersion k kToS h_factor) φ
    (g := specOver_toResidue openImmersion kToS h_factor (ArtinianLocalAlgCat.dualNumber Λ k)) ?_
  simp only [Category.assoc, pullbackSection_comp, Category.comp_id]

set_option backward.isDefEq.respectTransparency false in
/-- The induced homomorphism `Aut x0' →* Aut x0` on the fibres over `Spec(k[ε])` and
`Spec(k)`, sending a fibre automorphism of `x0'` to the vertical automorphism of `x0`
obtained by conjugating with the cartesian section. -/
noncomputable def restrictAut : Aut x0' →* Aut x0 where
  toFun α :=
    Fiber.isoMk
      { hom := pullbackSection openImmersion kToS h_factor X x0 x0' φ ≫
          Fiber.fiberInclusion.map α.hom ≫ φ
        inv := pullbackSection openImmersion kToS h_factor X x0 x0' φ ≫
          Fiber.fiberInclusion.map α.inv ≫ φ
        hom_inv_id := by
          rw [← Category.assoc _ _ (Fiber.fiberInclusion.map α.inv ≫ φ),
            pullbackSection_conjugate_comp]
          rw [Category.assoc, ← Category.assoc (Fiber.fiberInclusion.map α.hom)
            (Fiber.fiberInclusion.map α.inv) φ, ← Functor.map_comp, α.hom_inv_id,
            CategoryTheory.Functor.map_id, Category.id_comp, pullbackSection_comp]
          rfl
        inv_hom_id := by
          rw [← Category.assoc _ _ (Fiber.fiberInclusion.map α.hom ≫ φ),
            pullbackSection_conjugate_comp]
          rw [Category.assoc, ← Category.assoc (Fiber.fiberInclusion.map α.inv)
            (Fiber.fiberInclusion.map α.hom) φ, ← Functor.map_comp, α.inv_hom_id,
            CategoryTheory.Functor.map_id, Category.id_comp, pullbackSection_comp]
          rfl }
      (pullbackSection_conjugate_isHomLift openImmersion kToS h_factor X x0 x0' φ α.hom)
  map_one' := by
    apply Iso.ext
    apply Fiber.hom_ext
    change pullbackSection openImmersion kToS h_factor X x0 x0' φ ≫
      Fiber.fiberInclusion.map (𝟙 x0') ≫ φ = 𝟙 _
    rw [CategoryTheory.Functor.map_id, Category.id_comp, pullbackSection_comp]
  map_mul' α β := by
    apply Iso.ext
    apply Fiber.hom_ext
    change pullbackSection openImmersion kToS h_factor X x0 x0' φ ≫
        Fiber.fiberInclusion.map (β.hom ≫ α.hom) ≫ φ =
      (pullbackSection openImmersion kToS h_factor X x0 x0' φ ≫
        Fiber.fiberInclusion.map β.hom ≫ φ) ≫
      (pullbackSection openImmersion kToS h_factor X x0 x0' φ ≫
        Fiber.fiberInclusion.map α.hom ≫ φ)
    rw [← Category.assoc _ _ (Fiber.fiberInclusion.map α.hom ≫ φ),
      pullbackSection_conjugate_comp, Functor.map_comp]
    simp only [Category.assoc]

/-- The induced fibre automorphism of `x0` is the conjugate of `α` by the cartesian section. -/
theorem restrictAut_apply (α : Aut x0') :
    Fiber.fiberInclusion.map (restrictAut openImmersion kToS h_factor X x0 x0' φ α).hom =
      pullbackSection openImmersion kToS h_factor X x0 x0' φ ≫
        Fiber.fiberInclusion.map α.hom ≫ φ :=
  by
    change Fiber.fiberInclusion.map
      (Fiber.isoMk
        { hom := pullbackSection openImmersion kToS h_factor X x0 x0' φ ≫
            Fiber.fiberInclusion.map α.hom ≫ φ
          inv := pullbackSection openImmersion kToS h_factor X x0 x0' φ ≫
            Fiber.fiberInclusion.map α.inv ≫ φ
          hom_inv_id := _
          inv_hom_id := _ } _).hom = _
    exact Fiber.isoMk.hom.val _ _

/-- The group of infinitesimal automorphisms of `x0` along a cartesian pullback to
`Spec(k[ε])`. As a subgroup of `Aut x0'` it is the equalizer of precomposition
with the unique cartesian section. -/
noncomputable def infinitesimalAutomorphisms
    (openImmersion : Spec (CommRingCat.of Λ) ⟶ S) [IsOpenImmersion openImmersion]
    (kToS : Spec (CommRingCat.of k) ⟶ S) [LocallyOfFiniteType kToS]
    (h_factor : Spec.map (CommRingCat.ofHom (algebraMap Λ k)) ≫ openImmersion = kToS)
    (X : FiberedCategoryOver.Groupoids.{u + 1, u, u + 1, u} (Over S))
    (x0 : X.p.Fiber (Over.mk kToS)) (x0' : X.p.Fiber (specDualNumber openImmersion k))
    (φ : Fiber.fiberInclusion.obj x0' ⟶ Fiber.fiberInclusion.obj x0)
    [X.p.IsHomLift (specDualNumberToResidue openImmersion k kToS h_factor) φ]
    [X.p.IsStronglyCartesian (specDualNumberToResidue openImmersion k kToS h_factor) φ] :
    Subgroup (Aut x0') where
  carrier :=
    {α | pullbackSection openImmersion kToS h_factor X x0 x0' φ ≫
          Fiber.fiberInclusion.map α.hom =
        pullbackSection openImmersion kToS h_factor X x0 x0' φ}
  mul_mem' := by
    intro α β hα hβ
    change pullbackSection openImmersion kToS h_factor X x0 x0' φ ≫
      Fiber.fiberInclusion.map (β.hom ≫ α.hom) = _ at *
    rw [Functor.map_comp, ← Category.assoc, hβ, hα]
  one_mem' := by
    change pullbackSection openImmersion kToS h_factor X x0 x0' φ ≫
      Fiber.fiberInclusion.map (𝟙 x0') = _
    simp
  inv_mem' := by
    intro α hα
    change pullbackSection openImmersion kToS h_factor X x0 x0' φ ≫
      Fiber.fiberInclusion.map α.hom = _ at hα
    change pullbackSection openImmersion kToS h_factor X x0 x0' φ ≫
      Fiber.fiberInclusion.map α.inv = _
    calc
      pullbackSection openImmersion kToS h_factor X x0 x0' φ ≫
          Fiber.fiberInclusion.map α.inv =
          (pullbackSection openImmersion kToS h_factor X x0 x0' φ ≫
            Fiber.fiberInclusion.map α.hom) ≫ Fiber.fiberInclusion.map α.inv :=
        (congrArg (fun t => t ≫ Fiber.fiberInclusion.map α.inv) hα).symm
      _ = pullbackSection openImmersion kToS h_factor X x0 x0' φ := by
        rw [Category.assoc]
        change pullbackSection openImmersion kToS h_factor X x0 x0' φ ≫
          Fiber.fiberInclusion.map (α.hom ≫ α.inv) = _
        rw [α.hom_inv_id]
        simp

/-- Membership in `infinitesimalAutomorphisms` is the equalizer condition that a fibre
automorphism of `x0'` becomes the identity after precomposition with the cartesian
section. -/
theorem mem_infinitesimalAutomorphisms (α : Aut x0') :
    α ∈ infinitesimalAutomorphisms openImmersion kToS h_factor X x0 x0' φ ↔
      pullbackSection openImmersion kToS h_factor X x0 x0' φ ≫
          Fiber.fiberInclusion.map α.hom =
        pullbackSection openImmersion kToS h_factor X x0 x0' φ :=
  Iff.rfl

set_option backward.isDefEq.respectTransparency false in
/-- The subgroup of automorphisms fixing the residue section of a cartesian dual-number
pullback is the kernel of restriction to the residue fibre. -/
theorem infinitesimalAutomorphisms_eq_ker :
    infinitesimalAutomorphisms openImmersion kToS h_factor X x0 x0' φ =
      (restrictAut openImmersion kToS h_factor X x0 x0' φ).ker :=
  by
    ext α
    rw [mem_infinitesimalAutomorphisms, MonoidHom.mem_ker]
    constructor
    · intro h
      apply Iso.ext
      apply Fiber.hom_ext
      rw [restrictAut_apply, ← Category.assoc, h, pullbackSection_comp]
      rfl
    · intro h
      refine IsStronglyCartesian.ext X.p
        (f := specDualNumberToResidue openImmersion k kToS h_factor) φ
        (g := specOver_toResidue openImmersion kToS h_factor (ArtinianLocalAlgCat.dualNumber Λ k)) ?_
      have hh := congrArg (fun e : Aut x0 => Fiber.fiberInclusion.map e.hom) h
      rw [restrictAut_apply] at hh
      change pullbackSection openImmersion kToS h_factor X x0 x0' φ ≫
        Fiber.fiberInclusion.map α.hom ≫ φ = 𝟙 (Fiber.fiberInclusion.obj x0) at hh
      simpa only [Category.assoc, pullbackSection_comp] using hh

end AlgebraicGeometry.GroupoidsOver.Predeformation
