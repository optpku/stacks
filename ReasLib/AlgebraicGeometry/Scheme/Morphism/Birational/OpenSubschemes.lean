module

public import Mathlib.AlgebraicGeometry.Birational.Birational
public import Mathlib.AlgebraicGeometry.Birational.Composition

/-!
# Birationality via Open Subschemes

This file characterizes birationality of irreducible schemes by isomorphic
nonempty open subschemes, both absolutely and over a base scheme.
-/

@[expose] public section

open CategoryTheory
open scoped AlgebraicGeometry

namespace AlgebraicGeometry

/-- Two schemes have isomorphic nonempty open subschemes if each contains a nonempty open whose
associated scheme is isomorphic to that of the other. -/
def HasIsomorphicNonemptyOpenSubschemes (X Y : Scheme) : Prop :=
  ∃ U : X.Opens, ∃ V : Y.Opens,
    Nonempty U ∧ Nonempty V ∧ IsIsomorphic U.toScheme V.toScheme

/-- Two schemes over `S` have isomorphic nonempty open subschemes over `S` if their structure maps
restrict to isomorphic objects of `Over S` on some nonempty opens. -/
def HasIsomorphicNonemptyOpenSubschemesOver
    (S X Y : Scheme) [X.Over S] [Y.Over S] : Prop :=
  ∃ U : X.Opens, ∃ V : Y.Opens,
    Nonempty U ∧ Nonempty V ∧
      IsIsomorphic (Over.mk (U.ι ≫ (X ↘ S))) (Over.mk (V.ι ≫ (Y ↘ S)))

namespace Scheme

/-- Birationality in the category of irreducible schemes and dominant rational maps
(Stacks 0A20 (1)). Here `f.comp g` means first `f`, then `g`.

The partial-isomorphism notion `Scheme.Birational` is characterized by the same nonempty-open
criterion, but the equivalence with this categorical notion is the content of Stacks 0BAA. -/
def IsBirationalByDominantMaps (X Y : Scheme) [IrreducibleSpace X]
    [IrreducibleSpace Y] : Prop :=
  ∃ (f : X ⤏ Y) (g : Y ⤏ X) (hf : f.IsDominant) (hg : g.IsDominant),
    letI : f.IsDominant := hf
    letI : g.IsDominant := hg
    f.comp g = RationalMap.id X ∧ g.comp f = RationalMap.id Y

/-- Birationality in the category of irreducible `S`-schemes and dominant `S`-rational maps
(Stacks 0A20 (2)). The structure maps are explicit, so the predicate also applies to two
different `S`-structures on the same underlying scheme. -/
def IsBirationalOverByDominantMaps {S X Y : Scheme} (sX : X ⟶ S) (sY : Y ⟶ S)
    [IrreducibleSpace X] [IrreducibleSpace Y] : Prop :=
  letI : X.Over S := ⟨sX⟩
  letI : Y.Over S := ⟨sY⟩
  ∃ (f : X ⤏ Y) (g : Y ⤏ X) (hf : f.IsDominant) (hg : g.IsDominant),
    letI : f.IsDominant := hf
    letI : g.IsDominant := hg
    f.IsOver S ∧ g.IsOver S ∧
      f.comp g = RationalMap.id X ∧ g.comp f = RationalMap.id Y

/-- Two irreducible schemes are birational if and only if they have isomorphic nonempty open
subschemes. -/
theorem birational_iff_hasIsomorphicNonemptyOpenSubschemes
    (X Y : Scheme) [IrreducibleSpace X] [IrreducibleSpace Y] :
    IsBirationalByDominantMaps X Y ↔ HasIsomorphicNonemptyOpenSubschemes X Y := sorry

/-- Two irreducible schemes over `S` are birational over `S` if and only if they have nonempty open
subschemes that are isomorphic over `S`. -/
theorem birationalOver_iff_hasIsomorphicNonemptyOpenSubschemesOver
    (S X Y : Scheme) [X.Over S] [Y.Over S] [IrreducibleSpace X] [IrreducibleSpace Y] :
    IsBirationalOverByDominantMaps (X ↘ S) (Y ↘ S) ↔
      HasIsomorphicNonemptyOpenSubschemesOver S X Y := sorry

end Scheme

end AlgebraicGeometry
