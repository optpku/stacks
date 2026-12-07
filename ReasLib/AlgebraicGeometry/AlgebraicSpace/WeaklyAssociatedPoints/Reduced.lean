module

public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Reduced
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.WeaklyAssociatedPoints
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Dimension.CodimensionZero
public import ReasLib.AlgebraicGeometry.Scheme.WeaklyAssociatedPoints.GenericPoints
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Morphism.Etale

/-!
# Weakly associated points of reduced algebraic spaces

The weakly associated points of a reduced algebraic space are exactly its
codimension-zero points.
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry AlgebraicGeometry.AlgebraicSpace

noncomputable section

universe u

namespace AlgebraicGeometry.AlgebraicSpace

set_option backward.defeqAttrib.useBackward true in
set_option backward.isDefEq.respectTransparency false in
/-- The weakly associated points of a reduced algebraic space are exactly its
codimension-zero points. -/
@[stacks 0EN1]
theorem weakAss_eq_codimZeroPoints {S : Scheme.{u}} (X : AlgebraicSpace S)
    [IsReduced X] : X.weakAss = codimZeroPoints X := by
  ext x
  constructor
  · rintro ⟨U, a, u, ha, rfl, hu⟩
    have ha' : (MorphismProperty.over (@AlgebraicGeometry.Etale)).presheaf a := by
      simpa using ha.of_etale (𝟙 _) (ofOver_id_presheaf_etale U)
    letI : AlgebraicGeometry.IsReduced U.left :=
      (isReduced_iff_forallEtale X).mp inferInstance U a ha'
    have hu' : u ∈ genericPoints U.left := by
      rwa [← Scheme.weakAss_eq_genericPoints U.left]
    exact (localRingDimAt_eq_ringKrullDim_stalk a ha' u rfl).trans
      ((Scheme.mem_genericPoints_iff_ringKrullDim_stalk_eq_zero u).mp hu')
  · intro hx
    obtain ⟨U, p, hp, hsurj, hred⟩ := IsReduced.exists_reduced_etaleCover (X := X)
    letI : AlgebraicGeometry.IsReduced U.left := hred
    obtain ⟨u, hu⟩ := (Points.isOpenQuotientMap_mapOfOver p hp hsurj).surjective x
    refine ⟨U, p, u, etale_of_representedProperty (S := S) (X := ofOver U) (Y := X) p hp, hu, ?_⟩
    rw [Scheme.weakAss_eq_genericPoints U.left]
    exact (Scheme.mem_genericPoints_iff_ringKrullDim_stalk_eq_zero u).mpr
      ((localRingDimAt_eq_ringKrullDim_stalk p hp u hu).symm.trans hx)

/-- Membership in `X.weakAss` is equivalent to membership in `codimZeroPoints X`
when `X` is reduced. -/
theorem mem_weakAss_iff_mem_codimZeroPoints {S : Scheme.{u}}
    (X : AlgebraicSpace S) [IsReduced X] (x : Points X) :
    x ∈ X.weakAss ↔ x ∈ codimZeroPoints X := by
  rw [weakAss_eq_codimZeroPoints X]

end AlgebraicGeometry.AlgebraicSpace
