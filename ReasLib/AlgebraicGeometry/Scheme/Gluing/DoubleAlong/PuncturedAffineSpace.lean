module

public import ReasLib.AlgebraicGeometry.PuncturedAffineSpace.QuasiCompact
public import ReasLib.AlgebraicGeometry.Scheme.Gluing.DoubleAlong.QuasiSeparated
import Mathlib.Tactic.CrossRefAttribute

/-!
# Affine space with its zero section doubled

This module specializes the general doubling construction to the complement
of the zero section in affine space.
-/

@[expose] public section

open AlgebraicGeometry CategoryTheory
open scoped AlgebraicGeometry

noncomputable section

universe u

namespace AlgebraicGeometry.PuncturedAffineSpace.DoubleAlong

section CommRing

variable (ι : Type u) (k : Type u) [CommRing k]

/-- Affine space doubled along its punctured open. -/
@[stacks 01KL "doubled punctured affine space"]
noncomputable abbrev scheme : Scheme.{u} :=
  Scheme.doubleAlong (PuncturedAffineSpace.puncturedOpen ι k)

/-- The open immersion of the `i`-th copy of affine space into the doubled scheme. -/
@[stacks 01KL "doubled punctured affine chart map"]
noncomputable abbrev chartMap (i : Fin 2) :
    PuncturedAffineSpace.affineSpace ι k ⟶ scheme ι k :=
  Scheme.DoubleAlong.chartMap (PuncturedAffineSpace.puncturedOpen ι k) i

/-- One of the two canonical affine-space charts. -/
@[stacks 01KL "doubled punctured affine chart"]
abbrev chart (i : Fin 2) : (scheme ι k).Opens :=
  Scheme.DoubleAlong.chart (PuncturedAffineSpace.puncturedOpen ι k) i

/-- The canonical identification of a doubled punctured-affine chart with affine space. -/
@[stacks 01KL "doubled punctured affine chart isomorphism"]
noncomputable abbrev chartIso (i : Fin 2) :
    (chart ι k i).toScheme ≅ PuncturedAffineSpace.affineSpace ι k :=
  Scheme.DoubleAlong.chartIso (PuncturedAffineSpace.puncturedOpen ι k) i

/-- The two canonical charts cover the doubled scheme. -/
@[stacks 01KL "doubled punctured affine chart cover"]
theorem chart_cover : chart ι k 0 ⊔ chart ι k 1 = ⊤ := by
  exact Scheme.DoubleAlong.chart_cover (PuncturedAffineSpace.puncturedOpen ι k)

/-- Every canonical chart is affine. -/
@[stacks 01KL "doubled punctured affine charts"]
theorem chart_isAffineOpen (i : Fin 2) : IsAffineOpen (chart ι k i) := by
  exact Scheme.DoubleAlong.chart_isAffineOpen (PuncturedAffineSpace.puncturedOpen ι k) i

/-- The punctured affine space mapped into the doubled scheme through the first chart. -/
@[stacks 01KL "doubled punctured affine overlap map"]
noncomputable abbrev overlapMap :
    (PuncturedAffineSpace.puncturedOpen ι k).toScheme ⟶ scheme ι k :=
  Scheme.DoubleAlong.overlapMap (PuncturedAffineSpace.puncturedOpen ι k)

/-- The image of the punctured-affine-space overlap is the intersection of the two canonical
charts. -/
@[simp, stacks 01KL "doubled punctured-affine overlap range"]
theorem overlapMap_opensRange :
    (overlapMap ι k).opensRange = chart ι k 0 ⊓ chart ι k 1 := by
  exact Scheme.DoubleAlong.overlapMap_opensRange (PuncturedAffineSpace.puncturedOpen ι k)

/-- The punctured-affine-space overlap embeds through either canonical chart. -/
@[stacks 01KL "doubled punctured-affine overlap identification", reassoc]
theorem overlapMap_eq_secondChart :
    overlapMap ι k =
      (PuncturedAffineSpace.puncturedOpen ι k).ι ≫ chartMap ι k 1 := by
  exact Scheme.DoubleAlong.overlapMap_eq_secondChart (PuncturedAffineSpace.puncturedOpen ι k)

/-- The fold morphism from the doubled scheme to affine space. -/
@[stacks 01KL "doubled punctured affine fold"]
noncomputable abbrev fold : scheme ι k ⟶ PuncturedAffineSpace.affineSpace ι k :=
  Scheme.DoubleAlong.fold (PuncturedAffineSpace.puncturedOpen ι k)

/-- The restriction of the fold from a canonical chart to affine space. -/
@[stacks 01KL "doubled punctured affine chart comparison"]
noncomputable abbrev chartComparison (i : Fin 2) :
    (chart ι k i).toScheme ⟶ PuncturedAffineSpace.affineSpace ι k :=
  (chartIso ι k i).hom

/-- The fold restricts to the identity on each affine-space chart. -/
@[reassoc (attr := simp), stacks 01KL "doubled punctured affine fold on charts"]
theorem chartMap_fold (i : Fin 2) : chartMap ι k i ≫ fold ι k = 𝟙 _ := by
  exact Scheme.DoubleAlong.chartMap_fold (PuncturedAffineSpace.puncturedOpen ι k) i

/-- The structure morphism from the doubled scheme to `Spec k`. -/
@[stacks 01KL "doubled punctured affine structure morphism"]
noncomputable abbrev toBase : scheme ι k ⟶ Spec (CommRingCat.of k) :=
  fold ι k ≫ PuncturedAffineSpace.toBase ι k

/-- The canonical map from the polynomial coordinate ring to global sections of affine space
doubled along its punctured open, induced by the fold. -/
@[stacks 01KL "doubled punctured-affine global-sections comparison"]
noncomputable abbrev globalSectionsComparison :
    CommRingCat.of (PuncturedAffineSpace.coordinateRing ι k) ⟶
      Scheme.Γ.obj (Opposite.op (scheme ι k)) :=
  PuncturedAffineSpace.coordinateRingToGlobalSections ι k ≫
    Scheme.Γ.map (fold ι k).op

namespace globalSectionsComparison

/-- A chosen coordinate is a fine-grained witness that the fold induces an isomorphism on global
sections. -/
@[stacks 01KL "global sections from a coordinate"]
theorem isIso_of_coordinate (i : ι) :
    IsIso (globalSectionsComparison ι k) := sorry

/-- For a nonempty coordinate family, the fold induces an isomorphism on global sections. This
remains an ordinary theorem while its proof is deferred, so no inverse is selected from typeclass
search. -/
@[stacks 01KL "global sections of doubled punctured affine space"]
theorem isIso [Nonempty ι] :
    IsIso (globalSectionsComparison ι k) := by
  obtain ⟨i⟩ := ‹Nonempty ι›
  exact isIso_of_coordinate ι k i

end globalSectionsComparison

end CommRing

section Field

variable (ι : Type u) (k : Type u) [Field k]

/-- The origin in the `i`-th canonical chart. -/
@[stacks 01KL "the doubled origins"]
noncomputable abbrev origin (i : Fin 2) : scheme ι k :=
  Scheme.DoubleAlong.point (PuncturedAffineSpace.puncturedOpen ι k) i
    (PuncturedAffineSpace.origin ι k)

/-- Each origin lies in its corresponding affine chart. -/
@[stacks 01KL "doubled punctured affine origin membership"]
theorem origin_mem_chart (i : Fin 2) : origin ι k i ∈ chart ι k i := by
  exact Scheme.DoubleAlong.point_mem_chart (PuncturedAffineSpace.puncturedOpen ι k) i
    (PuncturedAffineSpace.origin ι k)

/-- The two origins in the doubled scheme are distinct. -/
@[stacks 01KL "doubled punctured affine distinct origins"]
theorem origin_ne : origin ι k 0 ≠ origin ι k 1 := by
  apply Scheme.DoubleAlong.point_zero_ne_point_one_of_not_mem
    (PuncturedAffineSpace.puncturedOpen ι k) (PuncturedAffineSpace.origin ι k)
  intro hmem
  exact (PuncturedAffineSpace.puncturedOpen.mem_iff_ne_origin ι k _).mp hmem rfl

/-- Folding either origin gives the ordinary affine-space origin. -/
@[simp, stacks 01KL "doubled punctured affine fold on origins"]
theorem fold_origin (i : Fin 2) :
    (fold ι k).base (origin ι k i) = PuncturedAffineSpace.origin ι k := by
  exact Scheme.DoubleAlong.fold_point (PuncturedAffineSpace.puncturedOpen ι k) i
    (PuncturedAffineSpace.origin ι k)

/-- A chosen coordinate witnesses that the doubled-origin scheme is not affine. -/
@[stacks 01KL "doubled punctured affine nonaffineness witness"]
theorem not_isAffine_of_coordinate (i : ι) : ¬ IsAffine (scheme ι k) := by
  intro h
  letI := h
  exact (Scheme.DoubleAlong.not_isSeparated_of_not_isClosed
    (PuncturedAffineSpace.puncturedOpen ι k)
    (PuncturedAffineSpace.puncturedOpen_not_isClosed_of_coordinate ι k i))
    (inferInstance : (scheme ι k).IsSeparated)

/-- If the coordinate family is nonempty, its doubled-origin scheme is not affine. -/
@[stacks 01KL "nonaffineness of doubled punctured affine space"]
theorem not_isAffine [Nonempty ι] : ¬ IsAffine (scheme ι k) := by
  obtain ⟨i⟩ := ‹Nonempty ι›
  exact not_isAffine_of_coordinate ι k i

/-- A chosen coordinate witnesses that the doubled-origin scheme is not separated. -/
@[stacks 01KL "doubled punctured affine nonseparatedness witness"]
theorem not_isSeparated_of_coordinate (i : ι) : ¬ (scheme ι k).IsSeparated := by
  exact Scheme.DoubleAlong.not_isSeparated_of_not_isClosed
    (PuncturedAffineSpace.puncturedOpen ι k)
    (PuncturedAffineSpace.puncturedOpen_not_isClosed_of_coordinate ι k i)

/-- If the coordinate family is nonempty, its doubled-origin scheme is not separated. -/
@[stacks 01KL "nonseparated doubled punctured affine space",
  stacks 0FXT "affine space with doubled origin is not separated"]
theorem not_isSeparated [Nonempty ι] : ¬ (scheme ι k).IsSeparated := by
  obtain ⟨i⟩ := ‹Nonempty ι›
  exact not_isSeparated_of_coordinate ι k i

/-- Two chosen distinct coordinates witness that the intersection of the canonical charts is not
affine. -/
@[stacks 01KL "doubled punctured affine nonaffine overlap witness"]
theorem chart_inf_not_isAffineOpen_of_coordinates (i j : ι) (hij : i ≠ j) :
    ¬ IsAffineOpen (chart ι k 0 ⊓ chart ι k 1) := by
  intro hinter
  let e := (overlapMap ι k).isoOpensRange ≪≫
    (scheme ι k).isoOfEq (overlapMap_opensRange ι k)
  letI : IsAffine ((chart ι k 0 ⊓ chart ι k 1).toScheme) := hinter
  letI : IsAffine ((PuncturedAffineSpace.puncturedOpen ι k).toScheme) :=
    IsAffine.of_isIso e.hom
  exact (PuncturedAffineSpace.puncturedOpen_not_isAffine_of_coordinates ι k i j hij)
    inferInstance

/-- If the coordinate family is nontrivial, the intersection of the canonical charts is not
affine. -/
@[stacks 01KL "nonaffine overlap of doubled punctured affine space"]
theorem chart_inf_not_isAffineOpen [Nontrivial ι] :
    ¬ IsAffineOpen (chart ι k 0 ⊓ chart ι k 1) := by
  obtain ⟨i, j, hij⟩ := exists_pair_ne ι
  exact chart_inf_not_isAffineOpen_of_coordinates ι k i j hij

end Field

section Infinite

variable (ι : Type u) [Infinite ι] (k : Type u) [CommRing k] [Nontrivial k]

/-- For infinitely many coordinates, the fold is not quasi-separated. -/
@[stacks 01KL]
theorem fold_not_quasiSeparated : ¬ QuasiSeparated (fold ι k) := by
  exact Scheme.DoubleAlong.fold_not_quasiSeparated
    (PuncturedAffineSpace.puncturedOpen ι k)
    (PuncturedAffineSpace.puncturedOpen_not_quasiCompact ι k)

/-- The mixed-chart overlap immersion is not quasi-compact. -/
@[stacks 01KL]
theorem overlap_not_quasiCompact :
    ¬ QuasiCompact ((chart ι k 0 ⊓ chart ι k 1).ι) := by
  intro h
  letI := h
  haveI : QuasiCompact (overlapMap ι k).opensRange.ι := by
    rw [overlapMap_opensRange ι k]
    infer_instance
  have hcomp : QuasiCompact ((overlapMap ι k).isoOpensRange.hom ≫
      (overlapMap ι k).opensRange.ι) := by infer_instance
  haveI : QuasiCompact (overlapMap ι k) := by
    rw [Scheme.Hom.isoOpensRange_hom_ι] at hcomp
    exact hcomp
  haveI : QuasiSeparated (chartMap ι k 1) := by infer_instance
  haveI : QuasiCompact ((PuncturedAffineSpace.puncturedOpen ι k).ι ≫ chartMap ι k 1) := by
    rw [← overlapMap_eq_secondChart ι k]
    infer_instance
  haveI : QuasiCompact ((PuncturedAffineSpace.puncturedOpen ι k).ι) :=
    QuasiCompact.of_comp (PuncturedAffineSpace.puncturedOpen ι k).ι (chartMap ι k 1)
  exact PuncturedAffineSpace.puncturedOpen_not_quasiCompact ι k inferInstance

/-- The named overlap morphism is not quasi-compact.  This is the morphism-level form of the
intersection statement above, so consumers of `overlapMap` need not transport the property
through `overlapMap_opensRange` themselves. -/
@[stacks 01KL "doubled punctured affine overlap morphism is not quasi-compact"]
theorem overlapMap_not_quasiCompact :
    ¬ QuasiCompact (overlapMap ι k) := by
  intro h
  letI := h
  have hrange : QuasiCompact (overlapMap ι k).opensRange.ι := by
    rw [← Scheme.Hom.isoOpensRange_inv_comp]
    infer_instance
  have hinf : QuasiCompact ((chart ι k 0 ⊓ chart ι k 1).ι) := by
    rw [← overlapMap_opensRange ι k]
    exact hrange
  exact overlap_not_quasiCompact ι k hinf

/-- The mixed-chart overlap is not compact as a subset of the doubled scheme. -/
@[stacks 01KL "doubled punctured affine noncompact overlap"]
theorem overlap_not_isCompact :
    ¬ IsCompact (((chart ι k 0 ⊓ chart ι k 1 : (scheme ι k).Opens)) :
      Set (scheme ι k)) := by
  intro hcompact
  let e := (overlapMap ι k).isoOpensRange ≪≫
    (scheme ι k).isoOfEq (overlapMap_opensRange ι k)
  letI : CompactSpace ((chart ι k 0 ⊓ chart ι k 1).toScheme) :=
    isCompact_iff_compactSpace.mp hcompact
  letI : CompactSpace ((PuncturedAffineSpace.puncturedOpen ι k).toScheme) :=
    Homeomorph.compactSpace e.hom.homeomorph.symm
  apply PuncturedAffineSpace.puncturedOpen_not_isCompact ι k
  rw [← Scheme.Opens.range_ι]
  have hs : IsCompact (Set.univ : Set ((PuncturedAffineSpace.puncturedOpen ι k).toScheme)) :=
    isCompact_univ
  simpa only [Set.image_univ] using hs.image
    (Scheme.Hom.continuous (PuncturedAffineSpace.puncturedOpen ι k).ι)

/-- With infinitely many coordinates, the structure morphism of the doubled-origin scheme is
not quasi-separated. -/
@[stacks 01KL]
theorem toBase_not_quasiSeparated : ¬ QuasiSeparated (toBase ι k) := by
  intro h
  letI := h
  haveI : QuasiSeparated (fold ι k) :=
    QuasiSeparated.of_comp (fold ι k) (PuncturedAffineSpace.toBase ι k)
  exact fold_not_quasiSeparated ι k inferInstance

end Infinite

end AlgebraicGeometry.PuncturedAffineSpace.DoubleAlong
