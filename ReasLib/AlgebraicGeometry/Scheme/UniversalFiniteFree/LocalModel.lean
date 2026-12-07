module

public import ReasLib.AlgebraicGeometry.Scheme.UniversalFiniteFree.SyntomicLocus

@[expose] public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open scoped AlgebraicGeometry

namespace UniversalFiniteFreeAlgebra

/-- Near a target point with nonempty fibre, every finite syntomic morphism is
a cartesian base change of the universal finite free family over its syntomic locus.

Stacks Project, Tag 0FL4, omits the nonempty-fibre hypothesis. It is needed because
the universal family in Tag 0FKZ has positive rank (`d ≥ 1`); the empty morphism
over a nonempty base is finite syntomic but has no such local model. -/
theorem exists_localModel {X Y : Scheme.{0}} (f : Y ⟶ X)
    [IsFinite f] [Syntomic f] (x : X) (hx_f : x ∈ Set.range f) :
    ∃ (d : ℕ+) (U : X.Opens) (hx : x ∈ U)
      (U_d : (baseScheme d).Opens)
      (hU_d : ∀ {T : Scheme.{0}} (g : T ⟶ baseScheme d),
        (∃ h : T ⟶ U_d.toScheme, h ≫ U_d.ι = g) ↔
          Syntomic (pullback.snd (projection d) g))
      (a : (f ⁻¹ᵁ U).toScheme ⟶ (projection d ⁻¹ᵁ U_d).toScheme)
      (b : U.toScheme ⟶ U_d.toScheme),
      IsPullback a (f ∣_ U) (projection d ∣_ U_d) b := sorry

end UniversalFiniteFreeAlgebra
