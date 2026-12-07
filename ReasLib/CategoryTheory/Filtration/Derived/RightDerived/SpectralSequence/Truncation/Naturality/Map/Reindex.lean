module

public import ReasLib.CategoryTheory.Filtration.Derived.RightDerived.SpectralSequence.Truncation.Naturality.Map.Definition
public import ReasLib.CategoryTheory.DerivedCategory.Preimage.Lift.Operations
public import Mathlib.Tactic.CrossRefAttribute

/-!
# Reindexing truncation-filtration realization maps

The chosen representative lift is part of a realization map, so transport along an equality of
derived morphisms has a single owner and a single family of laws.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits

noncomputable section

universe wA wB vA vB uA uB

namespace CategoryTheory.FilteredComplex.RightDerived.SpectralSequence.Truncation

variable {A : Type uA} [Category.{vA} A] [Abelian A] [HasDerivedCategory.{wA} A]
variable {B : Type uB} [Category.{vB} B] [Abelian B] [HasDerivedCategory.{wB} B]
variable (F : A ⥤ B) [F.Additive] [F.PreservesMonomorphisms]
  [Functor.RightDerived.KInjective.HasDerived F] [HasInjectiveResolutions A]

namespace Realization

/-- Reindex a truncation-filtration realization map along an equality of derived morphisms. -/
@[stacks 0BKM "reindexing truncation-filtration realization maps"]
noncomputable def Map.reindex
    {K L : DerivedCategory A} {f g : K ⟶ L}
    {S : Realization F K} {T : Realization F L}
    (h : f = g) (m : Map F f S T) : Map F g S T where
  lift := DerivedCategory.Preimage.Lift.reindex h m.lift
  original := m.original
  pageTwo_hom := by
    subst h
    exact m.pageTwo_hom
  target_hom := by
    subst h
    exact m.target_hom

/-- Reindexing transports the chosen lift along the same equality of derived morphisms. -/
@[simp, stacks 0BKM "lift carried by a reindexed truncation realization map"]
theorem Map.reindex_lift
    {K L : DerivedCategory A} {f g : K ⟶ L}
    {S : Realization F K} {T : Realization F L}
    (h : f = g) (m : Map F f S T) :
    (Map.reindex F h m).lift = DerivedCategory.Preimage.Lift.reindex h m.lift := by
  rfl

/-- Reindexing does not change the cochain map carried by the chosen lift. -/
@[simp, stacks 0BKM "cochain lift of a reindexed truncation realization map"]
theorem Map.reindex_lift_hom
    {K L : DerivedCategory A} {f g : K ⟶ L}
    {S : Realization F K} {T : Realization F L}
    (h : f = g) (m : Map F f S T) :
    (Map.reindex F h m).lift.hom = m.lift.hom := by
  rfl

/-- Reindexing leaves the filtered-model morphism unchanged. -/
@[simp, stacks 0BKM "filtered map after truncation realization reindexing"]
theorem Map.reindex_filteredMap
    {K L : DerivedCategory A} {f g : K ⟶ L}
    {S : Realization F K} {T : Realization F L}
    (h : f = g) (m : Map F f S T) :
    (Map.reindex F h m).filteredMap = m.filteredMap := by
  rfl

/-- Reindexing leaves the renumbered spectral-sequence morphism unchanged. -/
@[simp, stacks 0BKM "spectral-sequence map after truncation realization reindexing"]
theorem Map.reindex_sequenceMap
    {K L : DerivedCategory A} {f g : K ⟶ L}
    {S : Realization F K} {T : Realization F L}
    (h : f = g) (m : Map F f S T) :
    (Map.reindex F h m).sequenceMap = m.sequenceMap := by
  rfl

/-- Reindexing leaves the original generic realization map unchanged. -/
@[simp, stacks 0BKM "original map after truncation realization reindexing"]
theorem Map.reindex_original
    {K L : DerivedCategory A} {f g : K ⟶ L}
    {S : Realization F K} {T : Realization F L}
    (h : f = g) (m : Map F f S T) :
    (Map.reindex F h m).original = m.original := by
  rfl

/-- Reindexing preserves the association morphism after transporting its filtered-map index. -/
@[simp, stacks 0BKM "association morphism after truncation realization reindexing"]
theorem Map.toAssociationHom_reindex
    {K L : DerivedCategory A} {f g : K ⟶ L}
    {S : Realization F K} {T : Realization F L}
    (h : f = g) (m : Map F f S T) :
    ((Map.reindex_filteredMap F h m) ▸ (Map.reindex F h m).toAssociationHom) =
      m.toAssociationHom := by
  rfl

/-- Reindexing along reflexivity fixes a truncation-filtration realization map. -/
@[simp, stacks 0BKM "reflexive transport of a truncation realization map"]
theorem Map.reindex_rfl
    {K L : DerivedCategory A} {f : K ⟶ L}
    {S : Realization F K} {T : Realization F L} (m : Map F f S T) :
    Map.reindex F rfl m = m := by
  rfl

/-- Successive reindexings combine by equality transitivity. -/
@[simp, stacks 0BKM "transitivity of truncation realization-map transport"]
theorem Map.reindex_trans
    {K L : DerivedCategory A} {f f' f'' : K ⟶ L}
    {S : Realization F K} {T : Realization F L}
    (e : f = f') (e' : f' = f'') (m : Map F f S T) :
    Map.reindex F e' (Map.reindex F e m) =
      Map.reindex F (e.trans e') m := by
  cases e
  cases e'
  rfl

/-- Reindexing along an equality and its inverse recovers the realization map. -/
@[simp, stacks 0BKM "inverse transport of a truncation realization map"]
theorem Map.reindex_symm
    {K L : DerivedCategory A} {f f' : K ⟶ L}
    {S : Realization F K} {T : Realization F L}
    (e : f = f') (m : Map F f S T) :
    Map.reindex F e.symm (Map.reindex F e m) = m := by
  cases e
  rfl

end Realization

end CategoryTheory.FilteredComplex.RightDerived.SpectralSequence.Truncation
