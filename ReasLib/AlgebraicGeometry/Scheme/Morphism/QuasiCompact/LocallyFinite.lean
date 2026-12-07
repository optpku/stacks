module

public import Mathlib.AlgebraicGeometry.Morphisms.FiniteType
public import Mathlib.AlgebraicGeometry.Morphisms.QuasiCompact
public import ReasLib.AlgebraicGeometry.Scheme.UniversallyCatenary
public import ReasLib.Topology.LocallyFinite.Image
public import ReasLib.Topology.Specialization.Dimension

@[expose] public section

open CategoryTheory TopologicalSpace Topology

universe u v

namespace AlgebraicGeometry.Scheme.Hom

/-- Quasi-compact scheme morphisms preserve local finiteness after taking image closures.
No finiteness assumption over a base scheme is needed. -/
theorem locallyFinite_closure_image_of_quasiCompact
    {X Y : Scheme.{u}} (f : X ⟶ Y) [QuasiCompact f] {I : Type v}
    (Z : I → Set X) (hZ : LocallyFinite Z) :
    LocallyFinite (fun i ↦ closure (f.base '' Z i)) := by
  apply LocallyFinite.closure
  intro y
  obtain ⟨V, ⟨hVo, hVc⟩, hyV, -⟩ :=
    (PrespectralSpace.isTopologicalBasis (X := Y)).exists_subset_of_mem_open
      (Set.mem_univ y) isOpen_univ
  refine ⟨V, hVo.mem_nhds hyV, ?_⟩
  have hfin := hZ.finite_nonempty_inter_compact (f.isSpectralMap.2 hVo hVc)
  apply hfin.subset
  rintro i ⟨z, ⟨x, hx, rfl⟩, hz⟩
  exact ⟨x, hx, hz⟩

/-- A quasi-compact morphism between schemes locally of finite type over a universally catenary
scheme sends a locally finite family of closed subsets to a locally finite family of closures of
their images. -/
theorem locallyFinite_closure_image
    {S X Y : Scheme.{u}} [UniversallyCatenary S] (δ : S → ℤ) [IsDimensionFunction δ]
    (pX : X ⟶ S) [LocallyOfFiniteType pX] (pY : Y ⟶ S) [LocallyOfFiniteType pY]
    (f : X ⟶ Y) [QuasiCompact f] {I : Type v} (Z : I → Closeds X)
    (hZ : LocallyFinite (fun i ↦ (Z i : Set X))) :
    LocallyFinite (fun i ↦ closure (f.base '' (Z i : Set X))) := by
  exact f.locallyFinite_closure_image_of_quasiCompact _ hZ

end AlgebraicGeometry.Scheme.Hom
