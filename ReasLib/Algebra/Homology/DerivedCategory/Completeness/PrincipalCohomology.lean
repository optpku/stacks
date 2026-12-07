module

public import ReasLib.Algebra.Homology.DerivedCategory.Completeness
public import ReasLib.CategoryTheory.DerivedCategory.Limit.Cohomology
public import ReasLib.CategoryTheory.Linear.PrincipalPower.ModuleCat
public import Mathlib.Algebra.Homology.DerivedCategory.FullyFaithful
public import ReasLib.RingTheory.Ideal.Principal
import Mathlib.Tactic.CrossRefAttribute

/-!
# Cohomology of principal derived completion

This file records the two nonzero cohomological degrees of the derived completion of a module
with respect to a principal ideal.  It also gives the resulting short exact row for the
cohomology of the principal derived completion of an arbitrary object of `D(A)`.

@stack 0BKG
-/

@[expose] public section

noncomputable section

open CategoryTheory CategoryTheory.Limits
open CategoryTheory.SequentialInverseSystem

universe u

-- Local instance justification (defeq pin): use the standard derived-category localization in
-- both the completion object and all of its cohomology objects.
attribute [local instance] HasDerivedCategory.standard

namespace CategoryTheory.DerivedCategory.PrincipalCompletion

variable {A : Type u} [CommRing A]

/-- The derived completion of a module placed in cohomological degree zero. -/
@[stacks 0BKG "principal derived completion of a module"]
abbrev ofModule (f : A) (M : ModuleCat.{u} A) :
    DerivedCategory (ModuleCat.{u} A) :=
  DerivedCategory.derivedCompletionOf (principalIdeal f) (principalIdeal_fg f)
    ((DerivedCategory.singleFunctor (ModuleCat.{u} A) (0 : ℤ)).obj M)

/-- Degree-`p` cohomology of the principal derived completion of a module. -/
@[stacks 0BKG "principal derived-completion module cohomology"]
abbrev moduleHomology (f : A) (M : ModuleCat.{u} A) (p : ℤ) : ModuleCat.{u} A :=
  (DerivedCategory.homologyFunctor (ModuleCat.{u} A) p).obj (ofModule f M)

section CanonicalMaps

set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

/-- Morphisms from the selected completion to a complete object are determined by
precomposition with the specified completion unit. -/
theorem completion_hom_ext (f : A)
    {K L : DerivedCategory (ModuleCat.{u} A)}
    (hL : L.IsDerivedCompleteWithRespectTo (principalIdeal f))
    {a b : DerivedCategory.derivedCompletionOf (principalIdeal f) (principalIdeal_fg f) K ⟶ L}
    (h : DerivedCategory.toDerivedCompletion (principalIdeal f) (principalIdeal_fg f) K ≫ a =
      DerivedCategory.toDerivedCompletion (principalIdeal f) (principalIdeal_fg f) K ≫ b) :
    a = b := by
  let R := DerivedCategory.DerivedCompletion.chosenReflector
    (principalIdeal f) (principalIdeal_fg f)
  have hab : (⟨a⟩ : R.toFullSubcategory.obj K ⟶ ⟨L, hL⟩) = ⟨b⟩ :=
    (R.adjunction.homEquiv K ⟨L, hL⟩).injective h
  exact congrArg (fun g => g.hom) hab

/-- The actual projection to the `(n+1)`st principal-power quotient. -/
def quotientProjection (f : A) (M : ModuleCat.{u} A) (n : ℕ) :
    M ⟶ ModuleCat.PrincipalPower.quotientStage f M n :=
  ModuleCat.ofHom (ModuleCat.PrincipalPower.submodule f M (n + 1)).mkQ

/-- Quotient projections commute with the identity-induced tower transitions. -/
@[reassoc]
theorem quotientProjection_step (f : A) (M : ModuleCat.{u} A) (n : ℕ) :
    quotientProjection f M (n + 1) ≫ ModuleCat.PrincipalPower.quotientStep f M n =
      quotientProjection f M n := by
  ext x
  rfl

/-- A module killed by a power of `f`, here the concrete quotient stage, is derived complete.
This is a property of the specified stage, not an existence assertion selecting a model. -/
theorem quotientStage_isDerivedComplete (f : A) (M : ModuleCat.{u} A) (n : ℕ) :
    ((DerivedCategory.singleFunctor (ModuleCat.{u} A) (0 : ℤ)).obj
      (ModuleCat.PrincipalPower.quotientStage f M n)).IsDerivedCompleteWithRespectTo
        (principalIdeal f) := sorry

/-- Extend the specified quotient projection across the completion unit. The universal lift
uses the existing reflector, whose only inverse is that of its specified unit. -/
def toQuotientStage (f : A) (M : ModuleCat.{u} A) (n : ℕ) :
    ofModule f M ⟶ (DerivedCategory.singleFunctor (ModuleCat.{u} A) (0 : ℤ)).obj
      (ModuleCat.PrincipalPower.quotientStage f M n) :=
  DerivedCategory.DerivedCompletion.lift (principalIdeal f) (principalIdeal_fg f)
    (quotientStage_isDerivedComplete f M n)
    ((DerivedCategory.singleFunctor (ModuleCat.{u} A) (0 : ℤ)).map
      (quotientProjection f M n))

/-- The extended projection is normalized by the original quotient map. -/
@[reassoc]
theorem unit_toQuotientStage (f : A) (M : ModuleCat.{u} A) (n : ℕ) :
    DerivedCategory.toDerivedCompletion (principalIdeal f) (principalIdeal_fg f)
        ((DerivedCategory.singleFunctor (ModuleCat.{u} A) (0 : ℤ)).obj M) ≫
      toQuotientStage f M n =
    (DerivedCategory.singleFunctor (ModuleCat.{u} A) (0 : ℤ)).map
      (quotientProjection f M n) :=
  DerivedCategory.DerivedCompletion.toDerivedCompletion_comp_lift _ _ _ _

/-- The extended quotient projections form a compatible cone. -/
@[reassoc]
theorem toQuotientStage_step (f : A) (M : ModuleCat.{u} A) (n : ℕ) :
    toQuotientStage f M (n + 1) ≫
        (DerivedCategory.singleFunctor (ModuleCat.{u} A) (0 : ℤ)).map
          (ModuleCat.PrincipalPower.quotientStep f M n) =
      toQuotientStage f M n := by
  apply completion_hom_ext f (quotientStage_isDerivedComplete f M n)
  rw [← Category.assoc, unit_toQuotientStage, unit_toQuotientStage,
    ← Functor.map_comp, quotientProjection_step]

/-- The cohomology of the extended quotient projection, with the standard single-complex
cohomology identification. -/
def homologyToQuotientStage (f : A) (M : ModuleCat.{u} A) (n : ℕ) :
    moduleHomology f M 0 ⟶ ModuleCat.PrincipalPower.quotientStage f M n :=
  (DerivedCategory.homologyFunctor (ModuleCat.{u} A) 0).map (toQuotientStage f M n) ≫
    (DerivedCategory.singleFunctorCompHomologyFunctorIso (ModuleCat.{u} A) 0).hom.app _

/-- Compatibility survives application of degree-zero cohomology. -/
@[reassoc]
theorem homologyToQuotientStage_step (f : A) (M : ModuleCat.{u} A) (n : ℕ) :
    homologyToQuotientStage f M (n + 1) ≫
        ModuleCat.PrincipalPower.quotientStep f M n =
      homologyToQuotientStage f M n := by
  let H := DerivedCategory.homologyFunctor (ModuleCat.{u} A) 0
  let e := DerivedCategory.singleFunctorCompHomologyFunctorIso (ModuleCat.{u} A) 0
  let q := ModuleCat.PrincipalPower.quotientStep f M n
  have hn := e.hom.naturality q
  change H.map ((DerivedCategory.singleFunctor (ModuleCat.{u} A) 0).map q) ≫
      e.hom.app (ModuleCat.PrincipalPower.quotientStage f M n) =
    e.hom.app (ModuleCat.PrincipalPower.quotientStage f M (n + 1)) ≫ q at hn
  calc
    homologyToQuotientStage f M (n + 1) ≫ q =
        H.map (toQuotientStage f M (n + 1)) ≫
          (e.hom.app (ModuleCat.PrincipalPower.quotientStage f M (n + 1)) ≫ q) :=
      Category.assoc _ _ _
    _ = H.map (toQuotientStage f M (n + 1)) ≫
        (H.map ((DerivedCategory.singleFunctor (ModuleCat.{u} A) 0).map q) ≫
          e.hom.app (ModuleCat.PrincipalPower.quotientStage f M n)) :=
      congrArg (fun a => H.map (toQuotientStage f M (n + 1)) ≫ a) hn.symm
    _ = H.map (toQuotientStage f M (n + 1) ≫
        (DerivedCategory.singleFunctor (ModuleCat.{u} A) 0).map q) ≫
          e.hom.app (ModuleCat.PrincipalPower.quotientStage f M n) := by
      rw [Functor.map_comp, Category.assoc]
    _ = homologyToQuotientStage f M n := by
      rw [toQuotientStage_step]
      rfl

/-- The canonical map from degree-zero derived completion to ordinary completion.
It is induced by the actual quotient projections, without selecting a short exact sequence. -/
def toOrdinaryCompletion (f : A) (M : ModuleCat.{u} A) :
    moduleHomology f M 0 ⟶ limit (ModuleCat.PrincipalPower.quotientSystem f M) :=
  limit.lift _ {
    pt := moduleHomology f M 0
    π := NatTrans.ofOpSequence (G := ModuleCat.PrincipalPower.quotientSystem f M)
      (homologyToQuotientStage f M) (by
      intro n
      change (𝟙 _ ≫ homologyToQuotientStage f M n) =
        homologyToQuotientStage f M (n + 1) ≫
          (ModuleCat.PrincipalPower.quotientSystem f M).stepMap n
      rw [Category.id_comp]
      simpa only [SequentialInverseSystem.stepMap, SequentialInverseSystem.transitionMap,
        ModuleCat.PrincipalPower.quotientSystem, Functor.ofOpSequence_map_homOfLE_succ]
        using (homologyToQuotientStage_step f M n).symm) }

/-- The ordinary-completion comparison recovers the specified quotient-stage maps. -/
@[reassoc]
theorem toOrdinaryCompletion_π (f : A) (M : ModuleCat.{u} A) (n : ℕ) :
    toOrdinaryCompletion f M ≫
        limit.π (ModuleCat.PrincipalPower.quotientSystem f M) (Opposite.op n) =
      homologyToQuotientStage f M n := by
  apply limit.lift_π

end CanonicalMaps

/-- Example 15.94.5 (1) (Stacks `0BKG`): degree `-1` cohomology of the principal derived
completion of `M` is the principal Tate module of `M`. -/
@[stacks 0BKG "(1), degree minus one as the Tate module"]
theorem moduleHomologyNegOne_isIsomorphic_tateModule (f : A) (M : ModuleCat.{u} A) :
    IsIsomorphic (moduleHomology f M (-1)) (ModuleCat.PrincipalPower.tateModule f M) := sorry

/-- Example 15.94.5 (2) (Stacks `0BKG`): degree-zero cohomology of the principal derived
completion of `M` lies in the Milnor short exact sequence between the first derived limit of
principal-power torsion and the principal-adic completion of `M`. -/
@[stacks 0BKG "(2), degree-zero Milnor short exact sequence"]
theorem moduleHomologyZero_shortExact (f : A) (M : ModuleCat.{u} A) :
    ∃ (ι : firstDerivedLimit (ModuleCat.PrincipalPower.torsionSystem f M) ⟶
        moduleHomology f M 0)
      (π : moduleHomology f M 0 ⟶
        limit (ModuleCat.PrincipalPower.quotientSystem f M))
      (h : ι ≫ π = 0),
      (ShortComplex.mk ι π h).ShortExact := sorry

/-- Example 15.94.5 (3) (Stacks `0BKG`): the principal derived completion of a module has
cohomology only in degrees `-1` and `0`. -/
@[stacks 0BKG "(3), cohomological amplitude"]
theorem moduleHomology_isZero_of_ne_zero_or_negOne
    (f : A) (M : ModuleCat.{u} A) (p : ℤ) (hp0 : p ≠ 0) (hpneg1 : p ≠ -1) :
    IsZero (moduleHomology f M p) := sorry

/-- Example 15.94.5 (4) (Stacks `0BKG`): for `K ∈ D(A)`, degree-`p` cohomology of its
principal derived completion lies in a short exact sequence whose left term is degree-zero
cohomology of the completed module `H^p(K)` and whose right term is the Tate module of
`H^(p+1)(K)`. -/
@[stacks 0BKG "(4), cohomology short exact sequence"]
theorem cohomology_shortExact
    (f : A) (K : DerivedCategory (ModuleCat.{u} A)) (p : ℤ) :
    let H := DerivedCategory.homologyFunctor (ModuleCat.{u} A)
    ∃ (ι : moduleHomology f ((H p).obj K) 0 ⟶
        (H p).obj
          (DerivedCategory.derivedCompletionOf (principalIdeal f) (principalIdeal_fg f) K))
      (π : (H p).obj
          (DerivedCategory.derivedCompletionOf (principalIdeal f) (principalIdeal_fg f) K) ⟶
        ModuleCat.PrincipalPower.tateModule f ((H (p + 1)).obj K))
      (h : ι ≫ π = 0),
      (ShortComplex.mk ι π h).ShortExact := sorry

end CategoryTheory.DerivedCategory.PrincipalCompletion
