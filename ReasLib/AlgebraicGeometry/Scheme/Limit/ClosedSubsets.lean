module

public import Mathlib.AlgebraicGeometry.AffineTransitionLimit

@[expose] public section

open CategoryTheory Limits

universe u

namespace AlgebraicGeometry.Scheme.Limit

/-- A compatible family of nonempty closed subsets in a directed inverse system of
quasi-compact, quasi-separated schemes with affine transition morphisms contains the
projections of a point of any specified limit cone.

This is a source-facing specialization of
`AlgebraicGeometry.exists_mem_of_isClosed_of_nonempty`. Use that API for general
cofiltered diagrams or when only the closed subsets are quasi-compact; it does not
require the schemes to be quasi-separated. -/
theorem exists_point_mem_closed_of_compatible
    {I : Type u} [Preorder I] [Nonempty I] [IsDirected I (· ≤ ·)]
    (D : OrderDual I ⥤ Scheme.{u}) (c : Cone D) (hc : IsLimit c)
    [∀ i, CompactSpace (D.obj i)] [∀ i, QuasiSeparatedSpace (D.obj i)]
    [∀ {i i' : I} (hii' : i ≤ i'), IsAffineHom (D.map (homOfLE hii'))]
    (Z : ∀ i : I, Set (D.obj i))
    (hZ_closed : ∀ i, IsClosed (Z i))
    (hZ_nonempty : ∀ i, (Z i).Nonempty)
    (hZ_compat : ∀ {i i' : I} (hii' : i ≤ i'),
      Set.MapsTo (D.map (homOfLE hii')) (Z i') (Z i)) :
    ∃ s : c.pt, ∀ i, (c.π.app i) s ∈ Z i := by
  haveI {i j : OrderDual I} (f : i ⟶ j) : IsAffineHom (D.map f) := by
    have hf : homOfLE (leOfHom f) = f := Subsingleton.elim _ _
    simpa only [hf] using (inferInstance : IsAffineHom (D.map (homOfLE (leOfHom f))))
  exact AlgebraicGeometry.exists_mem_of_isClosed_of_nonempty D c hc Z
    hZ_closed hZ_nonempty (fun i ↦ (hZ_closed i).isCompact)
    (fun f ↦ by
      have hf : homOfLE (leOfHom f) = f := Subsingleton.elim _ _
      simpa only [hf] using hZ_compat (leOfHom f))

end AlgebraicGeometry.Scheme.Limit
