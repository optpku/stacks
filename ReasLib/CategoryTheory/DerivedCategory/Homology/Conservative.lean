module

public import ReasLib.CategoryTheory.DerivedCategory.Bounded
public import Mathlib.Algebra.Homology.DerivedCategory.HomologySequence
import Mathlib.Tactic.CrossRefAttribute

@[expose] public section

/-!
# Conservativity of Derived Cohomology

@stack 05RR

This leaf records the standard jointly conservative family of cohomology
functors on a derived category.  It is independent of boundedness choices and
is therefore owned by the derived-category homology layer rather than by a
particular Chapter 13 application.
-/

open CategoryTheory
open CategoryTheory.Limits

noncomputable section

universe w v u

namespace CategoryTheory

namespace DerivedCategory

variable {𝒜 : Type u} [Category.{v} 𝒜] [Abelian 𝒜] [HasDerivedCategory.{w} 𝒜]

/-- Deprecated compatibility alias for `_root_.DerivedCategory.isIso_iff`.
A morphism in `DerivedCategory 𝒜` is invertible exactly when every cohomology
functor maps it to an isomorphism (Stacks, Derived Categories, Section 05RR). -/
@[deprecated _root_.DerivedCategory.isIso_iff (since := "2026-11-14")]
theorem isIso_iff_homology_map_isIso
    {X Y : DerivedCategory 𝒜} (f : X ⟶ Y) :
    IsIso f ↔ ∀ i : ℤ, IsIso ((DerivedCategory.homologyFunctor 𝒜 i).map f) :=
  _root_.DerivedCategory.isIso_iff 𝒜 f

end DerivedCategory

end CategoryTheory
