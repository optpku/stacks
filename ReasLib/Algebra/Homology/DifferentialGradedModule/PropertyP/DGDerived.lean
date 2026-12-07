module

public import ReasLib.Algebra.Homology.DifferentialGradedModule.PropertyP.SmallReplacement
public import ReasLib.Algebra.Category.DifferentialGraded.Functor.CompositionHomotopy
public import ReasLib.CategoryTheory.Functor.Derived.ComputesAt.Subset.Left

/-!  Property-P source-definedness for differential graded derived functors.

The witness used below is the public small-universe replacement.  In particular, this
file does not obtain a resolving object by choosing from an existence proposition.
-/

@[expose] public section
noncomputable section

universe u v x z u' v'

open CategoryTheory
open DifferentialGradedCategory
open scoped DifferentialGradedCategory

namespace DifferentialGradedModule.PropertyP.DGDerived

variable {R : Type u} [CommRing R]
variable {A : CochainDGAlgebra.{u, v} R}

/-- A functor which sends quasi-isomorphisms between the specified Property-P models to
isomorphisms is left-derived everywhere, with the specified same-universe replacement
as its resolution witness. -/
theorem everywhereLeftDerived
    {D : Type u'} [Category.{v'} D]
    (F : K R (DifferentialGradedModule.{u, v} A) ⥤ D)
    [∀ n : ℤ, Small.{v} (A.X n)]
    (hF : ∀ {X Y : K R (DifferentialGradedModule.{u, v} A)} (f : X ⟶ Y),
      DifferentialGradedModule.HasPropertyP A X.obj →
      DifferentialGradedModule.HasPropertyP A Y.obj →
      DifferentialGradedModule.quasiIso A f → IsIso (F.map f)) :
    Functor.LeftDerived.EverywhereDefined F
      (DifferentialGradedModule.quasiIso.{u, v, v} A) := by
  apply Functor.LeftDerived.EverywhereDefined.of_subset F (DifferentialGradedModule.quasiIso A)
    (fun X : K R (DifferentialGradedModule.{u, v} A) =>
      DifferentialGradedModule.HasPropertyP A X.obj)
  · intro X
    let r := DifferentialGradedModule.PropertyP.homotopyReplacement A
    let a := DifferentialGradedModule.PropertyP.homotopyAugmentation A
    refine ⟨r.obj X, a.app X, ?_, ?_⟩
    · change DifferentialGradedModule.HasPropertyP A (r.obj X).obj
      exact ⟨(DifferentialGradedModule.PropertyP.Resolution.canonical A X.obj).filtration⟩
    · change DifferentialGradedModule.quasiIso A
        ((DifferentialGradedModule.toK A).map
          ((DifferentialGradedModule.PropertyP.Resolution.canonical A X.obj).π))
      exact (DifferentialGradedModule.PropertyP.Resolution.canonical A X.obj).quasiIso_π
  · intro X Y f hX hY hf
    exact hF f hX hY hf

/-- The corresponding pointwise computation statement, using the same specified replacement. -/
theorem computesLeftDerived
    {D : Type u'} [Category.{v'} D]
    (F : K R (DifferentialGradedModule.{u, v} A) ⥤ D)
    [∀ n : ℤ, Small.{v} (A.X n)]
    (hF : ∀ {X Y : K R (DifferentialGradedModule.{u, v} A)} (f : X ⟶ Y),
      DifferentialGradedModule.HasPropertyP A X.obj →
      DifferentialGradedModule.HasPropertyP A Y.obj →
      DifferentialGradedModule.quasiIso A f → IsIso (F.map f))
    {X : K R (DifferentialGradedModule.{u, v} A)}
    (hX : DifferentialGradedModule.HasPropertyP A X.obj) :
    Functor.LeftDerived.ComputesAt F
      (DifferentialGradedModule.quasiIso.{u, v, v} A) X := by
  apply Functor.LeftDerived.ComputesAt.of_mem_subset F (DifferentialGradedModule.quasiIso A)
    (fun X : K R (DifferentialGradedModule.{u, v} A) =>
      DifferentialGradedModule.HasPropertyP A X.obj)
  · intro Y
    let r := DifferentialGradedModule.PropertyP.homotopyReplacement A
    let a := DifferentialGradedModule.PropertyP.homotopyAugmentation A
    refine ⟨r.obj Y, a.app Y, ?_, ?_⟩
    · change DifferentialGradedModule.HasPropertyP A (r.obj Y).obj
      exact ⟨(DifferentialGradedModule.PropertyP.Resolution.canonical A Y.obj).filtration⟩
    · change DifferentialGradedModule.quasiIso A
        ((DifferentialGradedModule.toK A).map
          ((DifferentialGradedModule.PropertyP.Resolution.canonical A Y.obj).π))
      exact (DifferentialGradedModule.PropertyP.Resolution.canonical A Y.obj).quasiIso_π
  · intro Y Y' f hY hY' hf
    exact hF f hY hY' hf
  · exact hX

section Small
variable {A' : CochainDGAlgebra.{u, x} R} [∀ n : ℤ, Small.{v} (A'.X n)]

/-- Restricting along mutually inverse algebra maps gives the identity on homotopy categories. -/
theorem restriction_roundtrip
    {E : CochainDGAlgebra.{u, x} R} {G : CochainDGAlgebra.{u, z} R}
    (a : CochainDGAlgebra.Hom E G) (b : CochainDGAlgebra.Hom G E)
    (h : CochainDGAlgebra.Hom.comp b a = CochainDGAlgebra.Hom.id E) :
    b.restrictDgFunctor.mapK ⋙ a.restrictDgFunctor.mapK =
      𝟭 (K R (DifferentialGradedModule.{u, v} E)) := by
  rw [← CochainDGAlgebra.Hom.restrictDgFunctor_mapK_comp, h,
    CochainDGAlgebra.Hom.restrictDgFunctor_id, DgFunctor.id_mapK]

/-- The good objects are property-P after restriction to the specified small algebra. -/
abbrev smallPropertyP (X : K R (DifferentialGradedModule.{u, v} A')) : Prop :=
  HasPropertyP (SmallReplacement.algebra A')
    ((CochainDGAlgebra.shrinkDown.{u, x, v} A').restrictModule X.obj)

private theorem down_up :
    (CochainDGAlgebra.shrinkUp.{u, x, v} A').restrictDgFunctor.mapK ⋙
      (CochainDGAlgebra.shrinkDown.{u, x, v} A').restrictDgFunctor.mapK =
        𝟭 (K R (DifferentialGradedModule.{u, v} (SmallReplacement.algebra A'))) := by
  apply restriction_roundtrip
  apply CochainDGAlgebra.Hom.ext_map
  intro n
  apply LinearMap.ext
  exact CochainDGAlgebra.shrinkUp_shrinkDown A' n

private theorem up_down :
    (CochainDGAlgebra.shrinkDown.{u, x, v} A').restrictDgFunctor.mapK ⋙
      (CochainDGAlgebra.shrinkUp.{u, x, v} A').restrictDgFunctor.mapK =
        𝟭 (K R (DifferentialGradedModule.{u, v} A')) := by
  apply restriction_roundtrip
  apply CochainDGAlgebra.Hom.ext_map
  intro n
  apply LinearMap.ext
  exact CochainDGAlgebra.shrinkDown_shrinkUp A' n

/-- Quasi-isomorphisms between the small good objects are homotopy equivalences. -/
theorem smallPropertyP_isIso {X Y : K R (DifferentialGradedModule.{u, v} A')}
    (f : X ⟶ Y) (hX : smallPropertyP X) (hY : smallPropertyP Y)
    (hf : quasiIso A' f) : IsIso f := by
  let D := (CochainDGAlgebra.shrinkDown.{u, x, v} A').restrictDgFunctor.mapK
  let U := (CochainDGAlgebra.shrinkUp.{u, x, v} A').restrictDgFunctor.mapK
  have hq : quasiIso (SmallReplacement.algebra A') (D.map f) := by
    revert hf
    refine Quotient.inductionOn f ?_
    intro g hg n
    exact hg n
  haveI : IsIso (D.map f) := HasPropertyP.isIso_of_quasiIso hX hY _ hq
  have h : IsIso ((D ⋙ U).map f) := Functor.map_isIso U (D.map f)
  change IsIso (((CochainDGAlgebra.shrinkDown.{u, x, v} A').restrictDgFunctor.mapK ⋙
    (CochainDGAlgebra.shrinkUp.{u, x, v} A').restrictDgFunctor.mapK).map f) at h
  rw [up_down] at h
  exact h

/-- The specified small replacement, rather than an existence choice, covers every input. -/
theorem smallPropertyP_reaches (X : K R (DifferentialGradedModule.{u, v} A')) :
    ∃ (Y : K R (DifferentialGradedModule.{u, v} A')) (s : Y ⟶ X),
      smallPropertyP Y ∧ quasiIso A' s := by
  refine ⟨(SmallReplacement.homotopyReplacement A').obj X,
    (SmallReplacement.homotopyAugmentation A').app X, ?_,
    SmallReplacement.π_quasiIso A' X.obj⟩
  change HasPropertyP (SmallReplacement.algebra A')
    (((CochainDGAlgebra.shrinkUp.{u, x, v} A').restrictDgFunctor.mapK ⋙
      (CochainDGAlgebra.shrinkDown.{u, x, v} A').restrictDgFunctor.mapK).obj
        ((PropertyP.homotopyReplacement (SmallReplacement.algebra A')).obj
          ((CochainDGAlgebra.shrinkDown.{u, x, v} A').restrictDgFunctor.mapK.obj X))).obj
  rw [down_up]
  exact PropertyP.homotopyReplacement_propertyP _ _

/-- Independent source universes require only degreewise smallness of the algebra. -/
theorem everywhereLeftDerived_small
    {D : Type u'} [Category.{v'} D]
    (F : K R (DifferentialGradedModule.{u, v} A') ⥤ D) :
    Functor.LeftDerived.EverywhereDefined F (quasiIso A') := by
  apply Functor.LeftDerived.EverywhereDefined.of_subset F (quasiIso A') smallPropertyP
    smallPropertyP_reaches
  intro X Y f hX hY hf
  haveI := smallPropertyP_isIso f hX hY hf
  exact Functor.map_isIso F f
/-- Small good objects compute the pointwise left-derived value. -/
theorem computesLeftDerived_small
    {D : Type u'} [Category.{v'} D]
    (F : K R (DifferentialGradedModule.{u, v} A') ⥤ D)
    {X : K R (DifferentialGradedModule.{u, v} A')} (hX : smallPropertyP X) :
    Functor.LeftDerived.ComputesAt F (quasiIso A') X := by
  apply Functor.LeftDerived.ComputesAt.of_mem_subset F (quasiIso A') smallPropertyP
    smallPropertyP_reaches
  · intro Y Z f hY hZ hf
    haveI := smallPropertyP_isIso f hY hZ hf
    exact Functor.map_isIso F f
  · exact hX
end Small

end DifferentialGradedModule.PropertyP.DGDerived
