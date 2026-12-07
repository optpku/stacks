module

public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Action.Trivial
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Groupoid.Action
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Groupoid.Flat
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Groupoid.LocallyOfFinitePresentation
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Groupoid.Quotient.Small
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Action.Quotient.Comparison
public import ReasLib.AlgebraicGeometry.AlgebraicStack.Basic
public import ReasLib.AlgebraicGeometry.AlgebraicStack.Equivalence

/-!
# Algebraicity of trivial-action quotient stacks

The quotient stack of the trivial action of a group algebraic space over `B` is
algebraic exactly when its structural morphism to `B` is flat and locally of
finite presentation.
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry
open GroupoidAlgebraicSpace
open scoped Bicategory

universe u

namespace AlgebraicGeometry.GroupAlgebraicSpace

/-- The 06PL criterion together with the canonical comparisons to all three
0CQJ presentations. -/
theorem isAlgebraicStack_trivialAction_criterion_and_comparisons
    {S : Scheme.{u}} {B : AlgebraicSpace S} (G : GroupAlgebraicSpace B) :
    (AlgebraicStack
        (SmallQuotient.quotientStack (ofAction G (trivialAction G))) ↔
      AlgebraicSpace.Flat G.X.hom ∧
        AlgebraicSpace.LocallyOfFinitePresentation G.X.hom) ∧
      (∃ e : CategoryTheory.CartesianBasedFunctor
          (SmallQuotient.quotientStack
            (ofAction G (trivialAction G))).p
          (GroupoidAlgebraicSpace.fppfQuotientStack
            (GroupoidAlgebraicSpace.ofAction G (trivialAction G))).p,
        e.toBasedFunctor.IsEquivalence) ∧
      (AlgebraicGeometry.QuotientStack.GroupAction.equivalent G
          (trivialAction G)).toBasedFunctor.IsEquivalence ∧
      (AlgebraicGeometry.QuotientStack.GroupAction.toTorsors G
          (trivialAction G)).toBasedFunctor.IsEquivalence := sorry

/-- The quotient stack of the trivial action of a group algebraic space `G` on
`B` is algebraic if and only if `G.X.hom` is flat and locally of finite
presentation. -/
theorem isAlgebraicStack_trivialAction_iff {S : Scheme.{u}} {B : AlgebraicSpace S}
    (G : GroupAlgebraicSpace B) :
    AlgebraicStack (SmallQuotient.quotientStack (ofAction G (trivialAction G))) ↔
      AlgebraicSpace.Flat G.X.hom ∧
        AlgebraicSpace.LocallyOfFinitePresentation G.X.hom :=
  (isAlgebraicStack_trivialAction_criterion_and_comparisons G).1

/-- Any equivalent small-universe presentation has the same 06PL criterion. -/
theorem isAlgebraicStack_trivialAction_iff_of_equivalence
    {S : Scheme.{u}} {B : AlgebraicSpace S} (G : GroupAlgebraicSpace B)
    {X : GroupoidsOver S}
    (e : SmallQuotient.quotientStack (ofAction G (trivialAction G)) ≌ X) :
    AlgebraicStack X ↔
      AlgebraicSpace.Flat G.X.hom ∧
        AlgebraicSpace.LocallyOfFinitePresentation G.X.hom := by
  constructor
  · intro hX
    exact isAlgebraicStack_trivialAction_iff G |>.mp
      ((AlgebraicStack.iff_of_equivalence e).mpr hX)
  · intro hG
    exact (AlgebraicStack.iff_of_equivalence e).mp
      (isAlgebraicStack_trivialAction_iff G |>.mpr hG)

/-- The small and fppf quotient presentations admit an equivalence over
`(Sch/S)_fppf`. The witness is used only in proposition-valued transport. -/
theorem trivialAction_fppfQuotient_comparison_isEquivalence
    {S : Scheme.{u}} {B : AlgebraicSpace S} (G : GroupAlgebraicSpace B) :
    ∃ e : CategoryTheory.CartesianBasedFunctor
        (SmallQuotient.quotientStack
          (ofAction G (trivialAction G))).p
        (GroupoidAlgebraicSpace.fppfQuotientStack
          (GroupoidAlgebraicSpace.ofAction G (trivialAction G))).p,
      e.toBasedFunctor.IsEquivalence :=
  (isAlgebraicStack_trivialAction_criterion_and_comparisons G).2.1

/-- The canonical quotient-to-torsor-with-map comparison is an equivalence. -/
theorem trivialAction_groupAction_comparison_isEquivalence
    {S : Scheme.{u}} {B : AlgebraicSpace S} (G : GroupAlgebraicSpace B) :
    (AlgebraicGeometry.QuotientStack.GroupAction.equivalent G
      (trivialAction G)).toBasedFunctor.IsEquivalence := by
  infer_instance

/-- Forgetting the equivariant map to the trivial action gives an equivalence
with fppf torsors, without flatness or finite-presentation assumptions (0CQJ).
Those hypotheses are needed only for comparison with principal homogeneous spaces. -/
theorem trivialAction_torsors_comparison_isEquivalence
    {S : Scheme.{u}} {B : AlgebraicSpace S} (G : GroupAlgebraicSpace B) :
    (AlgebraicGeometry.QuotientStack.GroupAction.toTorsors G
      (trivialAction G)).toBasedFunctor.IsEquivalence :=
  (isAlgebraicStack_trivialAction_criterion_and_comparisons G).2.2.2

/-- The 06PL criterion for the fppf stackification presentation of `[B/G]`. -/
theorem isAlgebraicStack_trivialAction_fppfQuotient_iff
    {S : Scheme.{u}} {B : AlgebraicSpace S} (G : GroupAlgebraicSpace B) :
    BasedCategory.IsAlgebraicStack
        (fppfQuotientStack (ofAction G (trivialAction G))).toBasedCategory ↔
      AlgebraicSpace.Flat G.X.hom ∧
        AlgebraicSpace.LocallyOfFinitePresentation G.X.hom := by
  obtain ⟨e, he⟩ := trivialAction_fppfQuotient_comparison_isEquivalence G
  exact (BasedCategory.IsAlgebraicStack.iff_of_cartesianEquivalence
    (X := (SmallQuotient.quotientStack (ofAction G (trivialAction G))).toBasedCategory)
    (Y := (fppfQuotientStack (ofAction G (trivialAction G))).toBasedCategory)
    e he).symm.trans
      ((BasedCategory.IsAlgebraicStack.toBasedCategory_iff _).trans
        (isAlgebraicStack_trivialAction_iff G))

/-- The 06PL criterion for the torsor-with-equivariant-map model `[[B/G]]`. -/
theorem isAlgebraicStack_trivialAction_groupAction_iff
    {S : Scheme.{u}} {B : AlgebraicSpace S} (G : GroupAlgebraicSpace B) :
    BasedCategory.IsAlgebraicStack (BasedCategory.ofFunctor
        (AlgebraicGeometry.QuotientStack.GroupAction.forget G (trivialAction G))) ↔
      AlgebraicSpace.Flat G.X.hom ∧
        AlgebraicSpace.LocallyOfFinitePresentation G.X.hom := by
  exact (BasedCategory.IsAlgebraicStack.iff_of_cartesianEquivalence
    (X := (fppfQuotientStack (ofAction G (trivialAction G))).toBasedCategory)
    (Y := BasedCategory.ofFunctor
      (AlgebraicGeometry.QuotientStack.GroupAction.forget G (trivialAction G)))
    (AlgebraicGeometry.QuotientStack.GroupAction.equivalent G (trivialAction G))
    (trivialAction_groupAction_comparison_isEquivalence G)).symm.trans
      (isAlgebraicStack_trivialAction_fppfQuotient_iff G)

/-- The 06PL criterion for the fppf `G`-torsor model of the classifying stack. -/
theorem isAlgebraicStack_trivialAction_torsors_iff
    {S : Scheme.{u}} {B : AlgebraicSpace S} (G : GroupAlgebraicSpace B) :
    BasedCategory.IsAlgebraicStack (BasedCategory.ofFunctor (Torsors.forget G)) ↔
      AlgebraicSpace.Flat G.X.hom ∧
        AlgebraicSpace.LocallyOfFinitePresentation G.X.hom := by
  exact (BasedCategory.IsAlgebraicStack.iff_of_cartesianEquivalence
    (X := BasedCategory.ofFunctor
      (AlgebraicGeometry.QuotientStack.GroupAction.forget G (trivialAction G)))
    (Y := BasedCategory.ofFunctor (Torsors.forget G))
    (AlgebraicGeometry.QuotientStack.GroupAction.toTorsors G (trivialAction G))
    (trivialAction_torsors_comparison_isEquivalence G)).symm.trans
      (isAlgebraicStack_trivialAction_groupAction_iff G)

/-- If `G.X.hom` is flat and locally of finite presentation, then the quotient
stack of the trivial `G`-action on `B` is an algebraic stack. -/
instance instAlgebraicStack_trivialAction {S : Scheme.{u}} {B : AlgebraicSpace S}
    (G : GroupAlgebraicSpace B) [AlgebraicSpace.Flat G.X.hom]
    [AlgebraicSpace.LocallyOfFinitePresentation G.X.hom] :
    AlgebraicStack (SmallQuotient.quotientStack (ofAction G (trivialAction G))) :=
  (isAlgebraicStack_trivialAction_iff G).mpr ⟨inferInstance, inferInstance⟩

/-- If the quotient stack of the trivial `G`-action on `B` is algebraic, then
`G.X.hom` is flat. -/
theorem flat_hom_of_isAlgebraicStack_trivialAction {S : Scheme.{u}}
    {B : AlgebraicSpace S} (G : GroupAlgebraicSpace B)
    (h_algebraic : AlgebraicStack
      (SmallQuotient.quotientStack (ofAction G (trivialAction G)))) :
    AlgebraicSpace.Flat G.X.hom :=
  ((isAlgebraicStack_trivialAction_iff G).mp h_algebraic).1

/-- If the quotient stack of the trivial `G`-action on `B` is algebraic, then
`G.X.hom` is locally of finite presentation. -/
theorem locallyOfFinitePresentation_hom_of_isAlgebraicStack_trivialAction
    {S : Scheme.{u}} {B : AlgebraicSpace S} (G : GroupAlgebraicSpace B)
    (h_algebraic : AlgebraicStack
      (SmallQuotient.quotientStack (ofAction G (trivialAction G)))) :
    AlgebraicSpace.LocallyOfFinitePresentation G.X.hom :=
  ((isAlgebraicStack_trivialAction_iff G).mp h_algebraic).2

/-- For the trivial `G`-action on `B`, flatness of `G.X.hom` is equivalent to
flatness of the associated action groupoid. -/
theorem flat_hom_iff_flat_ofAction {S : Scheme.{u}} {B : AlgebraicSpace S}
    (G : GroupAlgebraicSpace B) :
    AlgebraicSpace.Flat G.X.hom ↔
      GroupoidAlgebraicSpace.Flat (ofAction G (trivialAction G)) := sorry

/-- For the trivial `G`-action on `B`, local finite presentation of `G.X.hom` is
equivalent to local finite presentation of the associated action groupoid. -/
theorem locallyOfFinitePresentation_hom_iff_ofAction {S : Scheme.{u}}
    {B : AlgebraicSpace S} (G : GroupAlgebraicSpace B) :
    AlgebraicSpace.LocallyOfFinitePresentation G.X.hom ↔
      GroupoidAlgebraicSpace.LocallyOfFinitePresentation
        (ofAction G (trivialAction G)) := sorry

end AlgebraicGeometry.GroupAlgebraicSpace
