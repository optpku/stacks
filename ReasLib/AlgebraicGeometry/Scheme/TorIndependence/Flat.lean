module

public import Mathlib.AlgebraicGeometry.Morphisms.Flat
public import ReasLib.AlgebraicGeometry.Scheme.TorIndependence
public import Mathlib.Algebra.Homology.ShortComplex.ModuleCat

@[expose] public section

open CategoryTheory

universe u

namespace AlgebraicGeometry.Scheme.TorIndependentOver

private theorem isZero_tor_of_flat_left {R : Type u} [CommRing R]
    (M N : ModuleCat R) [Module.Flat R M] {p : ℕ} (hp : 0 < p) :
    Limits.IsZero (ModuleCat.Tor.obj p M N) := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hp)
  let F := (CategoryTheory.MonoidalCategory.tensoringLeft (ModuleCat R)).obj M
  let P := projectiveResolution N
  change Limits.IsZero ((F.leftDerived (n + 1)).obj N)
  apply Limits.IsZero.of_iso _ (P.isoLeftDerivedObj F (n + 1))
  erw [← HomologicalComplex.exactAt_iff_isZero_homology]
  rw [HomologicalComplex.exactAt_iff' _ (n + 2) (n + 1) n
    ((ComplexShape.down ℕ).prev_eq' rfl) (by simp)]
  rw [ShortComplex.ShortExact.moduleCat_exact_iff_function_exact]
  exact Module.Flat.lTensor_exact M
    ((ShortComplex.ShortExact.moduleCat_exact_iff_function_exact _).mp (P.exact_succ n))

/-- A scheme flat over the base is Tor independent over that base from every other scheme. -/
theorem of_flat_left {X Y S : Scheme.{u}} (f : X ⟶ S) (g : Y ⟶ S) [Flat f] :
    TorIndependentOver (Over.mk f) (Over.mk g) := by
  intro x y h p hp
  letI : Algebra (S.presheaf.stalk (f.base x)) (X.presheaf.stalk x) :=
    (f.stalkMap x).hom.toAlgebra
  refine @isZero_tor_of_flat_left _ _ _ _ ?_ p hp
  change Module.Flat (S.presheaf.stalk (f.base x)) (X.presheaf.stalk x)
  exact Flat.stalkMap f x

end AlgebraicGeometry.Scheme.TorIndependentOver
