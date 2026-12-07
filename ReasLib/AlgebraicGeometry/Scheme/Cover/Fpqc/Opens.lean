module

public import ReasLib.AlgebraicGeometry.Scheme.Cover.Fpqc

/-!
# Descent of open subsets along fpqc coverings

Compatible open subsets on the members of an fpqc covering family descend
uniquely to an open subset of the target scheme.
-/

@[expose] public section

open CategoryTheory Limits
open scoped AlgebraicGeometry

universe u v

namespace AlgebraicGeometry.Scheme.FpqcCovering

variable {T : Scheme.{u}} {ι : Type v} {family : ι → Over T}

/-- The canonical fpqc predicate supplies finite affine refinements without any
smallness assumption on the original index type. -/
theorem affine_refinement (hfamily : Scheme.FpqcCovering family) :
    HasAffineRefinement family := by
  let E : PreZeroHypercover T :=
    ⟨ι, fun i ↦ (family i).left, fun i ↦ (family i).hom⟩
  have h : E.presieve₀ ∈ Scheme.fpqcPrecoverage T := hfamily
  haveI : QuasiCompactCover E := Scheme.presieve₀_mem_qcPrecoverage_iff.mp h.1
  intro U hU
  exact QuasiCompactCover.exists_isAffineOpen_of_isCompact E hU.isCompact

/-- Every arrow in a canonical fpqc covering is flat. -/
theorem flat (hfamily : Scheme.FpqcCovering family) (i : ι) :
    Flat (family i).hom := by
  let E : PreZeroHypercover T :=
    ⟨ι, fun i ↦ (family i).left, fun i ↦ (family i).hom⟩
  have h : E.presieve₀ ∈ Scheme.fpqcPrecoverage T := hfamily
  exact (Scheme.presieve₀_mem_precoverage_iff E).mp h.2 |>.2 i

/-- The arrows of an fpqc covering are jointly surjective on points. -/
theorem jointly_surjective (hfamily : Scheme.FpqcCovering family) (x : T) :
    ∃ i, ∃ y : (family i).left, (family i).hom y = x := by
  let E : PreZeroHypercover T :=
    ⟨ι, fun i ↦ (family i).left, fun i ↦ (family i).hom⟩
  have h : E.presieve₀ ∈ Scheme.fpqcPrecoverage T := hfamily
  exact (Scheme.presieve₀_mem_precoverage_iff E).mp h.2 |>.1 x

/-- Compatibility on scheme-theoretic overlaps saturates the union of images.
This set-theoretic statement does not require the family to cover the target. -/
theorem preimage_iUnion_image
    (W : (i : ι) → ((family i).left).Opens)
    (hcompat : ∀ i j : ι,
      pullback.fst (family i).hom (family j).hom ⁻¹ᵁ W i =
        pullback.snd (family i).hom (family j).hom ⁻¹ᵁ W j) (i : ι) :
    (family i).hom ⁻¹' (⋃ j, (family j).hom '' (W j : Set (family j).left)) =
      (W i : Set (family i).left) := by
  ext x
  constructor
  · intro hx
    obtain ⟨j, y, hy, heq⟩ := Set.mem_iUnion.mp hx
    obtain ⟨z, hz₁, hz₂⟩ := Scheme.Pullback.exists_preimage_pullback x y heq.symm
    have hz : z ∈ pullback.snd (family i).hom (family j).hom ⁻¹ᵁ W j := by
      change pullback.snd (family i).hom (family j).hom z ∈ W j
      rwa [hz₂]
    rw [← hcompat i j] at hz
    change pullback.fst (family i).hom (family j).hom z ∈ W i at hz
    rwa [hz₁] at hz
  · intro hx
    exact Set.mem_iUnion.mpr ⟨i, x, hx, rfl⟩

/-- Openness can be checked on an fpqc covering. Only the finite affine
refinement over each affine open is assembled into a coproduct of schemes. -/
theorem isOpen_of_preimages (hfamily : Scheme.FpqcCovering family) (s : Set T)
    (hs : ∀ i, IsOpen ((family i).hom ⁻¹' s)) : IsOpen s := by
  classical
  rw [T.affineCover.isOpenCover_opensRange.isOpen_iff_inter]
  intro k
  let U : T.Opens := (T.affineCover.f k).opensRange
  have hU : IsAffineOpen U := isAffineOpen_opensRange _
  obtain ⟨n, a, V, hV, hcover⟩ := hfamily.affine_refinement U hU
  let b (j : Fin n) : (V j : Scheme) ⟶ T := (V j).ι ≫ (family (a j)).hom
  have hb (j : Fin n) : Set.range (b j) ⊆ Set.range U.ι := by
    rw [Scheme.Opens.range_ι]
    rintro _ ⟨x, rfl⟩
    rw [← hcover]
    exact Set.mem_iUnion.mpr ⟨j, x.1, x.2, rfl⟩
  let g (j : Fin n) : (V j : Scheme) ⟶ (U : Scheme) := IsOpenImmersion.lift U.ι (b j) (hb j)
  have hg (j : Fin n) : g j ≫ U.ι = b j := IsOpenImmersion.lift_fac _ _ _
  letI (j : Fin n) : IsAffine (V j) := hV j
  letI : IsAffine U := hU
  letI (j : Fin n) : Flat (family (a j)).hom := hfamily.flat _
  letI (j : Fin n) : Flat (g j) := by
    apply MorphismProperty.of_postcomp @Flat (W' := @IsOpenImmersion) (g j) U.ι inferInstance
    rw [hg j]
    dsimp [b]
    infer_instance
  let q : (∐ fun j : Fin n ↦ (V j : Scheme)) ⟶ (U : Scheme) := Sigma.desc g
  have hq (j : Fin n) (x : V j) : q (Sigma.ι (fun j : Fin n ↦ (V j : Scheme)) j x) = g j x := by
    rw [← Scheme.Hom.comp_apply, Sigma.ι_desc]
  letI : Surjective q := ⟨fun x ↦ by
    have hx : U.ι x ∈ (U : Set T) := x.2
    rw [← hcover] at hx
    obtain ⟨j, y, hy, heq⟩ := Set.mem_iUnion.mp hx
    refine ⟨Sigma.ι (fun j : Fin n ↦ (V j : Scheme)) j ⟨y, hy⟩, ?_⟩
    rw [hq]
    apply U.ι.isOpenEmbedding.injective
    rw [← Scheme.Hom.comp_apply, hg]
    exact heq⟩
  have hopen : IsOpen (q ⁻¹' (U.ι ⁻¹' s)) := by
    let 𝒱 := sigmaOpenCover (fun j : Fin n ↦ (V j : Scheme))
    rw [𝒱.isOpenCover_opensRange.isOpen_iff_inter]
    intro j
    rw [Scheme.Hom.coe_opensRange, ← Set.image_preimage_eq_inter_range]
    apply (𝒱.f j).isOpenEmbedding.isOpenMap
    change IsOpen ((Sigma.ι (fun j : Fin n ↦ (V j : Scheme)) j) ⁻¹' (q ⁻¹' (U.ι ⁻¹' s)))
    have heq : (Sigma.ι (fun j : Fin n ↦ (V j : Scheme)) j) ⁻¹' (q ⁻¹' (U.ι ⁻¹' s)) =
        (V j).ι ⁻¹' ((family (a j)).hom ⁻¹' s) := by
      ext x
      simp only [Set.mem_preimage, hq]
      rw [← Scheme.Hom.comp_apply, hg]
      rfl
    rw [heq]
    exact (hs (a j)).preimage (V j).ι.continuous
  have hopenU : IsOpen (U.ι ⁻¹' s) :=
    (AlgebraicGeometry.Flat.isQuotientMap_of_surjective q).isOpen_preimage.mp hopen
  have himage := U.ι.isOpenEmbedding.isOpenMap _ hopenU
  simpa only [Set.image_preimage_eq_inter_range, Scheme.Opens.range_ι] using himage

/-- Pairwise-compatible open subsets on the members of an fpqc covering family
descend to a unique open subset of the target. -/
theorem existsUnique_open {T : Scheme.{u}} {ι : Type v}
    {family : ι → Over T} (hfamily : Scheme.FpqcCovering family)
    (W : (i : ι) → ((family i).left).Opens)
    (hcompat : ∀ i j : ι,
      pullback.fst (family i).hom (family j).hom ⁻¹ᵁ W i =
        pullback.snd (family i).hom (family j).hom ⁻¹ᵁ W j) :
    ∃! V : T.Opens, ∀ i : ι, W i = (family i).hom ⁻¹ᵁ V := by
  let s : Set T := ⋃ i, (family i).hom '' (W i : Set (family i).left)
  have hpre (i : ι) : (family i).hom ⁻¹' s = (W i : Set (family i).left) :=
    preimage_iUnion_image W hcompat i
  have hopen : IsOpen s := hfamily.isOpen_of_preimages s fun i ↦ by
    rw [hpre i]
    exact (W i).isOpen
  refine ⟨⟨s, hopen⟩, ?_, ?_⟩
  · intro i
    exact SetLike.coe_injective (hpre i).symm
  · intro V hV
    apply SetLike.coe_injective
    ext x
    obtain ⟨i, y, rfl⟩ := hfamily.jointly_surjective x
    change (family i).hom y ∈ V ↔ (family i).hom y ∈ s
    calc
      (family i).hom y ∈ V ↔ y ∈ W i := (SetLike.ext_iff.mp (hV i) y).symm
      _ ↔ (family i).hom y ∈ s := (Set.ext_iff.mp (hpre i) y).symm

end AlgebraicGeometry.Scheme.FpqcCovering
