module

public import Mathlib.Algebra.Category.Grp.Zero
public import Mathlib.CategoryTheory.ObjectProperty.FunctorCategory.PreservesLimits
public import Mathlib.CategoryTheory.Preadditive.Yoneda.Basic
public import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Products
public import Mathlib.CategoryTheory.Preadditive.AdditiveFunctor
public import Mathlib.Tactic.CrossRefAttribute

@[expose] public section

/-!
# Compact Objects in Preadditive Categories

@stack 07LS
@stack 09QH

This module owns the coproduct-preservation notion of compact object.  It is
independent of derived categories: in a preadditive category, compactness asks
for preservation of every existing small coproduct.
-/

open CategoryTheory
open CategoryTheory.Limits
open CategoryTheory.ObjectProperty
open Opposite
open scoped ZeroObject

universe w z v u v' u'

namespace CategoryTheory.Limits

variable {C : Type u} [Category.{v} C] [HasZeroMorphisms C]
    {I : Type z} {X : I → C}

set_option backward.isDefEq.respectTransparency false in
/-- Removing zero summands from a specified coproduct leaves its apex and universal property
unchanged.  A cocone on the retained family is extended by zero on the omitted summands. -/
noncomputable def Cofan.IsColimit.restrictToSubtype
    {c : Cofan X} (hc : IsColimit c) (P : I → Prop)
    (hzero : ∀ i, ¬ P i → IsZero (X i)) :
    IsColimit (Cofan.mk c.pt (fun i : {i // P i} ↦ c.inj i.1)) := by
  classical
  refine Cofan.IsColimit.mk _
    (fun s ↦ hc.desc (Cofan.mk s.pt (fun i ↦ if hi : P i then s.inj ⟨i, hi⟩ else 0)))
    ?_ ?_
  · intro s i
    simpa [i.property] using Cofan.IsColimit.fac hc
      (fun i ↦ if hi : P i then s.inj ⟨i, hi⟩ else 0) i.1
  · intro s m hm
    apply Cofan.IsColimit.hom_ext hc
    intro i
    by_cases hi : P i
    · calc
        c.inj i ≫ m = s.inj ⟨i, hi⟩ := hm ⟨i, hi⟩
        _ = c.inj i ≫ hc.desc
            (Cofan.mk s.pt (fun i ↦ if hi : P i then s.inj ⟨i, hi⟩ else 0)) := by
          simpa [hi] using (Cofan.IsColimit.fac hc
            (fun i ↦ if hi : P i then s.inj ⟨i, hi⟩ else 0) i).symm
    · exact (hzero i hi).eq_of_src _ _

set_option backward.isDefEq.respectTransparency false in
/-- Restore the zero summands omitted from a coproduct, keeping the specified injections. -/
noncomputable def Cofan.IsColimit.ofSubtype
    (c : Cofan X) (P : I → Prop)
    (hc : IsColimit (Cofan.mk c.pt (fun i : {i // P i} ↦ c.inj i.1)))
    (hzero : ∀ i, ¬ P i → IsZero (X i)) : IsColimit c := by
  classical
  refine Cofan.IsColimit.mk _
    (fun s ↦ hc.desc (Cofan.mk s.pt (fun i : {i // P i} ↦ s.inj i.1))) ?_ ?_
  · intro s i
    by_cases hi : P i
    · exact hc.fac (Cofan.mk s.pt (fun i : {i // P i} ↦ s.inj i.1)) ⟨⟨i, hi⟩⟩
    · exact (hzero i hi).eq_of_src _ _
  · intro s m hm
    exact hc.uniq (Cofan.mk s.pt (fun i : {i // P i} ↦ s.inj i.1)) m
      (fun i ↦ hm i.as.1)

set_option backward.isDefEq.respectTransparency false in
/-- The nonzero summands of an existing coproduct form a small type in any local Hom universe.
They inject into the endomorphisms of the coproduct via the canonical diagonal projections.
This makes no assertion that the full index type is small. -/
theorem Cofan.IsColimit.small_nonzero [LocallySmall.{w} C]
    {c : Cofan X} (hc : IsColimit c) : Small.{w} {i // ¬ IsZero (X i)} := by
  classical
  let e (i : {i // ¬ IsZero (X i)}) : c.pt ⟶ c.pt :=
    hc.desc (Cofan.mk c.pt (fun j ↦ if j = i.1 then c.inj j else 0))
  apply small_of_injective (f := e)
  intro i j hij
  apply Subtype.ext
  by_contra h
  have hi : c.inj i.1 = 0 := by
    calc
      c.inj i.1 = c.inj i.1 ≫ e i := by
        simpa [e] using (Cofan.IsColimit.fac hc
          (fun k ↦ if k = i.1 then c.inj k else 0) i.1).symm
      _ = c.inj i.1 ≫ e j := congrArg (fun f ↦ c.inj i.1 ≫ f) hij
      _ = 0 := by
        simpa [e, h] using Cofan.IsColimit.fac hc
          (fun k ↦ if k = j.1 then c.inj k else 0) i.1
  have hid : 𝟙 (X i.1) = 0 := by
    have hp := Cofan.IsColimit.fac hc
      (Function.update (fun _ ↦ 0) i.1 (𝟙 (X i.1))) i.1
    simpa [hi] using hp.symm
  exact i.2 ((IsZero.iff_id_eq_zero _).2 hid)

end CategoryTheory.Limits

namespace CategoryTheory.Functor

variable {C : Type u} [Category.{v} C] [HasZeroMorphisms C]
    {D : Type u'} [Category.{v'} D] [HasZeroMorphisms D]

/-- To preserve every existing coproduct, a functor preserving zero morphisms only needs to
preserve coproducts indexed in a local Hom universe of its source.  For a larger index, first
restrict to the nonzero summands, prove that support small using the actual coproduct, and
reindex along `equivShrink`. -/
theorem preservesCoproductsOfShape_of_locallySmall [LocallySmall.{w} C]
    (G : C ⥤ D) [G.PreservesZeroMorphisms]
    (hG : ∀ J : Type w, PreservesColimitsOfShape (Discrete J) G) (I : Type z) :
    PreservesColimitsOfShape (Discrete I) G := by
  classical
  letI (X : I → C) : PreservesColimit (Discrete.functor X) G := {
    preserves := fun {c} hc ↦ by
      let P (i : I) : Prop := ¬ IsZero (X i)
      have hzero (i : I) (hi : ¬ P i) : IsZero (X i) := not_not.mp hi
      letI : Small.{w} {i // P i} := Cofan.IsColimit.small_nonzero hc
      letI := hG (Shrink.{w} {i // P i})
      letI : PreservesColimitsOfShape (Discrete {i // P i}) G :=
        preservesColimitsOfShape_of_equiv
          (Discrete.equivalence (equivShrink.{w} {i // P i}).symm) G
      let hc' := Cofan.IsColimit.restrictToSubtype hc P hzero
      let hmap := isColimitOfPreserves G hc'
      apply Nonempty.intro
      refine (Cofan.isColimitMapCoconeEquiv G X c).symm ?_
      apply Cofan.IsColimit.ofSubtype _ P
        ((Cofan.isColimitMapCoconeEquiv G (fun i : {i // P i} ↦ X i.1) _).toFun hmap)
      intro i hi
      exact G.map_isZero (hzero i hi)
  }
  exact preservesColimitsOfShape_of_discrete G

end CategoryTheory.Functor

namespace CategoryTheory

section

variable {D : Type u} [Category.{v} D] [Preadditive D]

/-- An object is compact when its preadditive coyoneda functor preserves all small coproducts.
Here the defining index universe is the category's morphism universe.  Indices in a
smaller universe are handled by an explicit `Small` witness and transport below. -/
@[stacks 07LS, mk_iff isCompactObject_iff]
class IsCompactObject (K : D) : Prop where
  /-- Preservation of coproducts indexed in the category's morphism universe. -/
  preservesCoproducts (I : Type v) :
    PreservesColimitsOfShape (Discrete I) (preadditiveCoyoneda.obj (op K))

/-- A compact object preserves coproducts indexed by every universe with an explicit
`Small` witness in the defining universe.  The index is first shrunk to that universe, so this
does not infer smallness from `LocallySmall` or silently change the coproduct under test. -/
instance instPreservesCoproductsOfIsCompactObject (K : D) [hK : IsCompactObject K]
    (I : Type w) [Small.{v} I] :
    PreservesColimitsOfShape (Discrete I) (preadditiveCoyoneda.obj (op K)) := by
  letI := hK.preservesCoproducts (Shrink I)
  exact preservesColimitsOfShape_of_equiv
    (Discrete.equivalence (equivShrink I).symm)
    (preadditiveCoyoneda.obj (op K))

/-- Construct the existing compact-object condition by testing coproducts in a local Hom
universe, even when the encoded Hom types live in a larger universe. -/
theorem IsCompactObject.of_preservesCoproducts_of_locallySmall [LocallySmall.{w} D]
    (K : D)
    (hK : ∀ I : Type w, PreservesColimitsOfShape (Discrete I)
      (preadditiveCoyoneda.obj (op K))) : IsCompactObject K := by
  constructor
  intro I
  exact Functor.preservesCoproductsOfShape_of_locallySmall
    (preadditiveCoyoneda.obj (op K)) hK I

/-- Compactness can be tested in any specified local Hom universe.  In particular, a derived
category with encoded Hom universe `u+1` and `u`-small Homs can use its `u`-indexed coproducts. -/
theorem isCompactObject_iff_preservesCoproducts_of_locallySmall [LocallySmall.{w} D]
    (K : D) : IsCompactObject K ↔
      ∀ I : Type w, PreservesColimitsOfShape (Discrete I)
        (preadditiveCoyoneda.obj (op K)) := by
  constructor
  · intro hK I
    exact Functor.preservesCoproductsOfShape_of_locallySmall
      (preadditiveCoyoneda.obj (op K))
      (fun J : Type v ↦ hK.preservesCoproducts J) I
  · exact IsCompactObject.of_preservesCoproducts_of_locallySmall K

/-- The full subcategory of compact objects. -/
@[stacks 09QH]
abbrev compactObjectSubcategory (D : Type u) [Category.{v} D] [Preadditive D] :
    Type u := ObjectProperty.FullSubcategory (IsCompactObject : ObjectProperty D)

end

section

variable {D : Type u} [Category.{v} D] [HasZeroObject D] [Preadditive D]

/-- The zero object is compact. -/
instance isCompactObject_zero : IsCompactObject (0 : D) := sorry

end

end CategoryTheory
