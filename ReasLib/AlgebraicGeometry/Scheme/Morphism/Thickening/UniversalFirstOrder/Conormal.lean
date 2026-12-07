module

public import Mathlib.AlgebraicGeometry.Morphisms.FormallyUnramified
public import ReasLib.AlgebraicGeometry.Scheme.Morphism.Thickening.UniversalFirstOrder
public import ReasLib.AlgebraicGeometry.Scheme.Module.Conormal
public import Mathlib.AlgebraicGeometry.Morphisms.Immersion

@[expose] public section

open CategoryTheory

universe u

namespace AlgebraicGeometry.Thickening.IsUniversalFirstOrder

/-- The conormal sheaf of a universal first-order thickening of a formally unramified
morphism. -/
noncomputable def conormalSheaf {X : Scheme.{u}} (T : Thickening.Over X)
    [FormallyUnramified T.left.hom] [IsUniversalFirstOrder T] : T.left.left.Modules :=
  Scheme.Hom.conormalSheaf T.hom.left

/-- The conormal sheaf of a universal first-order thickening is the conormal sheaf of its
defining immersion. -/
theorem conormalSheaf_eq {X : Scheme.{u}} (T : Thickening.Over X)
    [FormallyUnramified T.left.hom] [IsUniversalFirstOrder T] :
    conormalSheaf T = Scheme.Hom.conormalSheaf T.hom.left := rfl

/-- The specified comparison from the immersion conormal to the universal conormal. -/
noncomputable def immersionComparison {X : Scheme.{u}} (T : Thickening.Over X)
    [FormallyUnramified T.left.hom] [IsUniversalFirstOrder T]
    [IsImmersion T.left.hom] :
    Scheme.Hom.conormalSheaf T.left.hom ⟶ conormalSheaf T :=
  (Scheme.Modules.pullbackId T.left.left).inv.app _ ≫
    Scheme.Hom.Conormal.map
      (f := 𝟙 T.left.left) (i := T.hom.left) (i' := T.left.hom)
      (g := T.right.hom) ⟨by simpa using (CategoryTheory.Over.w T.hom).symm⟩

/-- For an immersion the specified comparison is invertible (Stacks 04F5). -/
theorem immersionComparison_isIso {X : Scheme.{u}} (T : Thickening.Over X)
    [FormallyUnramified T.left.hom] [IsUniversalFirstOrder T]
    [IsImmersion T.left.hom] : IsIso (immersionComparison T) := sorry

/-- The canonical immersion comparison isomorphism, with the specified forward map. -/
noncomputable def immersionIso {X : Scheme.{u}} (T : Thickening.Over X)
    [FormallyUnramified T.left.hom] [IsUniversalFirstOrder T]
    [IsImmersion T.left.hom] :
    Scheme.Hom.conormalSheaf T.left.hom ≅ conormalSheaf T :=
  letI := immersionComparison_isIso T
  asIso (immersionComparison T)

@[simp] theorem immersionIso_hom {X : Scheme.{u}} (T : Thickening.Over X)
    [FormallyUnramified T.left.hom] [IsUniversalFirstOrder T]
    [IsImmersion T.left.hom] : (immersionIso T).hom = immersionComparison T := rfl

end AlgebraicGeometry.Thickening.IsUniversalFirstOrder
