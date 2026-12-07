module

public import ReasLib.AlgebraicGeometry.Scheme.Cover.StandardSmooth
public import ReasLib.AlgebraicGeometry.Scheme.Morphism.Smooth.AtPoint
public import Mathlib.AlgebraicGeometry.Morphisms.UniversallyOpen
public import Mathlib.Data.Fintype.EquivFin

/-!
# Standard smooth refinements of smooth covering families

This module provides finite standard smooth refinements of smooth covering
families of affine schemes.
-/

@[expose] public section

open CategoryTheory

universe u v

namespace AlgebraicGeometry.Scheme.SmoothCovering

/-- Every smooth covering family of an affine scheme admits a finite refinement
by standard smooth affine charts that are open in members of the original
covering family. -/
theorem exists_standardSmoothRefinement
    {T : Scheme.{u}} [IsAffine T] {ι : Type v} {family : ι → CategoryTheory.Over T}
    (hfamily : SmoothCovering family) :
    ∃ 𝒱 : StandardSmoothCovering T,
      ∃ φ : CategoryTheory.SemiRepresentableFamily.Over.Hom 𝒱.toOverFamily
          (CategoryTheory.SemiRepresentableFamily.Over.ofArrows
            (fun i : ι ↦ (family i).left) (fun i ↦ (family i).hom)),
        ∀ j : Fin 𝒱.n, IsOpenImmersion ((φ.f j).left) := by
  classical
  have hfamily' := (Scheme.ofArrows_mem_precoverage_iff @Smooth).mp hfamily
  -- Index all standard smooth affine opens, so no choice of local charts is needed.
  let J := Σ i : ι, { U : (family i).left.affineOpens //
    StandardSmooth (U.1.ι ≫ (family i).hom) }
  let map (j : J) : j.2.1.1.toScheme ⟶ T := j.2.1.1.ι ≫ (family j.1).hom
  have hopen (j : J) : IsOpen (Set.range (map j)) := by
    letI : Smooth (family j.1).hom := hfamily'.2 j.1
    exact (map j).isOpenMap.isOpen_range
  have hcover (t : T) : ∃ j : J, t ∈ Set.range (map j) := by
    obtain ⟨i, x, hx⟩ := hfamily'.1 t
    letI : Smooth (family i).hom := hfamily'.2 i
    obtain ⟨U, hxU, hstd⟩ := (family i).hom.exists_standardSmooth_affineChart x
    exact ⟨⟨i, U, hstd⟩, ⟨x, hxU⟩, hx⟩
  obtain ⟨s, hs⟩ := (isCompact_univ : IsCompact (Set.univ : Set T)).elim_finite_subcover
    (fun j : J ↦ Set.range (map j)) hopen (by
      intro t _
      exact Set.mem_iUnion.mpr (hcover t))
  -- Enumerate the finite subcover; `s` may be empty when the target is empty.
  let index (j : Fin s.card) : J := (s.equivFin.symm j).val
  let 𝒱 : StandardSmoothCovering T :=
    { n := s.card
      U := fun j ↦ (index j).2.1.1.toScheme
      map := fun j ↦ map (index j)
      isAffine := fun j ↦ (index j).2.1.2
      isStandardSmooth := fun j ↦ (index j).2.2
      cover := fun t ↦ by
        obtain ⟨j, htj⟩ := Set.mem_iUnion.mp (hs (Set.mem_univ t))
        obtain ⟨hj, htj⟩ := Set.mem_iUnion.mp htj
        refine ⟨s.equivFin ⟨j, hj⟩, ?_⟩
        change t ∈ Set.range (map (index (s.equivFin ⟨j, hj⟩)))
        have hindex : index (s.equivFin ⟨j, hj⟩) = j :=
          congrArg Subtype.val (s.equivFin.symm_apply_apply ⟨j, hj⟩)
        rw [hindex]
        exact htj }
  let φ : SemiRepresentableFamily.Over.Hom 𝒱.toOverFamily
      (SemiRepresentableFamily.Over.ofArrows
        (fun i : ι ↦ (family i).left) (fun i ↦ (family i).hom)) :=
    { α := fun j ↦ (index j).1
      f := fun j ↦ Over.homMk (index j).2.1.1.ι (by rfl) }
  refine ⟨𝒱, φ, ?_⟩
  intro j
  exact inferInstanceAs (IsOpenImmersion (index j).2.1.1.ι)

end AlgebraicGeometry.Scheme.SmoothCovering
