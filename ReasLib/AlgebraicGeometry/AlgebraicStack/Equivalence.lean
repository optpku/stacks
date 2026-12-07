module

public import ReasLib.AlgebraicGeometry.AlgebraicStack.DeligneMumford
public import ReasLib.CategoryTheory.Bicategory.Equivalence.ObjectProperty
public import ReasLib.CategoryTheory.Fibered.Groupoids.Hom

/-!
# Equivalence-invariance of algebraic and Deligne-Mumford stacks

Being an algebraic stack or a Deligne-Mumford stack over a scheme is invariant
under equivalence of categories over its big fppf site.
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry
open scoped Bicategory

noncomputable section

universe u v w v' w'

namespace AlgebraicGeometry

namespace AlgebraicStack

/-- Being an algebraic stack is closed under bicategorical equivalence of
categories fibred in groupoids over `(Sch/S)_fppf`. -/
instance objectProperty.isClosedUnderEquivalences (S : Scheme.{u}) :
    (objectProperty S).IsClosedUnderEquivalences := sorry

/-- An algebraic stack remains an algebraic stack after transport across an
equivalence of categories fibred in groupoids over `(Sch/S)_fppf`. -/
theorem of_equivalence {S : Scheme.{u}} {X Y : GroupoidsOver S} (e : X ≌ Y)
    [AlgebraicStack X] : AlgebraicStack Y := sorry

/-- Equivalent categories fibred in groupoids over `(Sch/S)_fppf` are algebraic
stacks simultaneously. -/
theorem iff_of_equivalence {S : Scheme.{u}} {X Y : GroupoidsOver S} (e : X ≌ Y) :
    AlgebraicStack X ↔ AlgebraicStack Y := sorry

end AlgebraicStack

namespace DeligneMumfordStack

/-- Being a Deligne-Mumford stack is closed under bicategorical equivalence of
categories fibred in groupoids over `(Sch/S)_fppf`. -/
instance objectProperty.isClosedUnderEquivalences (S : Scheme.{u}) :
    (objectProperty S).IsClosedUnderEquivalences := sorry

/-- A Deligne-Mumford stack remains a Deligne-Mumford stack after transport
across an equivalence of categories fibred in groupoids over `(Sch/S)_fppf`. -/
theorem of_equivalence {S : Scheme.{u}} {X Y : GroupoidsOver S} (e : X ≌ Y)
    [DeligneMumfordStack X] : DeligneMumfordStack Y := sorry

/-- Equivalent categories fibred in groupoids over `(Sch/S)_fppf` are
Deligne-Mumford stacks simultaneously. -/
theorem iff_of_equivalence {S : Scheme.{u}} {X Y : GroupoidsOver S} (e : X ≌ Y) :
    DeligneMumfordStack X ↔ DeligneMumfordStack Y := sorry

end DeligneMumfordStack

end AlgebraicGeometry

namespace CategoryTheory.BasedCategory

open scoped BasedFunctor

/-- A category over the big fppf site is an algebraic stack if it is equivalent
over the site to an algebraic stack in the standard universe. This also applies
to presentations with larger total categories or Hom types. The presentation
and its equivalence are only existentially quantified; no data are selected. -/
def IsAlgebraicStack {S : Scheme.{u}} (X : BasedCategory.{v, w} (Over S)) : Prop :=
  ∃ (Y : GroupoidsOver S) (F : Y.toBasedCategory ⥤ᵇ X),
    F.IsEquivalence ∧ AlgebraicStack Y

/-- A category over the big fppf site is a Deligne-Mumford stack when its projection
is fibred in groupoids and the resulting groupoid fibration is a Deligne-Mumford stack. -/
def IsDeligneMumfordStack {S : Scheme.{u}} (X : BasedCategory.{u, u + 1} (Over S)) : Prop :=
  ∃ h : Functor.IsFibered.InGroupoids X.p, DeligneMumfordStack (⟨X, h⟩ : GroupoidsOver S)

/-- On a category fibred in groupoids, the algebraic-stack predicate agrees with
the algebraic-stack class of the original groupoid fibration. -/
theorem IsAlgebraicStack.toBasedCategory_iff {S : Scheme.{u}} (X : GroupoidsOver S) :
    IsAlgebraicStack X.toBasedCategory ↔ AlgebraicStack X := by
  constructor
  · rintro ⟨Y, F, hF, hY⟩
    rcases hF.nonempty with ⟨q⟩
    let f : Y ⟶ X := FiberedCategoryOver.Groupoids.ofBasedFunctor F
    let g : X ⟶ Y := FiberedCategoryOver.Groupoids.ofBasedFunctor q.inverse
    let e : Y ≌ X := Bicategory.Equivalence.mkOfAdjointifyUnit
      (FiberedCategoryOver.Groupoids.BasedFunctorIso.lift q.unitIso : 𝟙 Y ≅ f ≫ g)
      (FiberedCategoryOver.Groupoids.BasedFunctorIso.lift q.counitIso : g ≫ f ≅ 𝟙 X)
    exact (AlgebraicStack.iff_of_equivalence e).mp hY
  · intro hX
    exact ⟨X, 𝟭 X.toBasedCategory, inferInstance, hX⟩

/-- Algebraicity is invariant under equivalence over the site, including
between total categories in different universes. -/
theorem IsAlgebraicStack.iff_of_basedEquivalence {S : Scheme.{u}}
    {X : BasedCategory.{v, w} (Over S)} {Y : BasedCategory.{v', w'} (Over S)}
    (F : X ⥤ᵇ Y) (hF : F.IsEquivalence) :
    IsAlgebraicStack X ↔ IsAlgebraicStack Y := by
  constructor
  · rintro ⟨Z, E, hE, hZ⟩
    exact ⟨Z, E ⋙ F, hE.comp hF, hZ⟩
  · rintro ⟨Z, E, hE, hZ⟩
    rcases hF.nonempty with ⟨q⟩
    exact ⟨Z, E ⋙ q.inverse, hE.comp ⟨⟨q.symm⟩⟩, hZ⟩

/-- A cartesian equivalence transports algebraicity across presentation
universes without choosing a quasi-inverse as library data. -/
theorem IsAlgebraicStack.iff_of_cartesianEquivalence {S : Scheme.{u}}
    {X : BasedCategory.{v, w} (Over S)} {Y : BasedCategory.{v', w'} (Over S)}
    (F : CartesianBasedFunctor X.p Y.p) (hF : F.toBasedFunctor.IsEquivalence) :
    IsAlgebraicStack X ↔ IsAlgebraicStack Y :=
  iff_of_basedEquivalence F.toBasedFunctor hF

/-- In the standard universe, the presentation-invariant predicate agrees
with the original criterion using the category's own groupoid fibration. -/
theorem IsAlgebraicStack.iff_exists_fibered {S : Scheme.{u}}
    (X : BasedCategory.{u, u + 1} (Over S)) :
    IsAlgebraicStack X ↔
      ∃ h : Functor.IsFibered.InGroupoids X.p,
        AlgebraicStack (⟨X, h⟩ : GroupoidsOver S) := by
  constructor
  · intro hX
    obtain ⟨Y, F, hF, hY⟩ := hX
    letI := hF
    let h : Functor.IsFibered.InGroupoids X.p :=
      (BasedFunctor.IsEquivalence.inGroupoids_iff F).mp inferInstance
    exact ⟨h, (toBasedCategory_iff (⟨X, h⟩ : GroupoidsOver S)).mp ⟨Y, F, hF, hY⟩⟩
  · rintro ⟨h, hX⟩
    exact (toBasedCategory_iff (⟨X, h⟩ : GroupoidsOver S)).mpr hX

/-- On a category fibred in groupoids, the Deligne-Mumford-stack predicate agrees
with the Deligne-Mumford-stack class of the original groupoid fibration. -/
theorem IsDeligneMumfordStack.toBasedCategory_iff {S : Scheme.{u}} (X : GroupoidsOver S) :
    IsDeligneMumfordStack X.toBasedCategory ↔ DeligneMumfordStack X := sorry

/-- Equivalent categories over the big fppf site are algebraic stacks simultaneously. -/
theorem IsAlgebraicStack.iff_of_equivalence {S : Scheme.{u}}
    {X Y : BasedCategory.{u, u + 1} (Over S)} (e : X ≌ Y) :
    IsAlgebraicStack X ↔ IsAlgebraicStack Y :=
  iff_of_basedEquivalence e.hom (BasedFunctor.hom.isEquivalence e)

/-- Equivalent categories over the big fppf site are Deligne-Mumford stacks simultaneously. -/
theorem IsDeligneMumfordStack.iff_of_equivalence {S : Scheme.{u}}
    {X Y : BasedCategory.{u, u + 1} (Over S)} (e : X ≌ Y) :
    IsDeligneMumfordStack X ↔ IsDeligneMumfordStack Y := sorry

end CategoryTheory.BasedCategory
