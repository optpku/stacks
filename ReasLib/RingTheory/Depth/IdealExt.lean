module

public import Mathlib.Algebra.Category.ModuleCat.Ext.Basic
public import Mathlib.Algebra.Homology.LocalCohomology
public import ReasLib.Algebra.Module.IdealPower.Predicate
public import ReasLib.RingTheory.Depth

@[expose] public section

open scoped ENat

universe u

namespace Ideal

variable {A M : Type u} [CommRing A] [IsNoetherianRing A]
  [AddCommGroup M] [Module A M] [Module.Finite A M]

/-- The derived-category and linear-Yoneda Ext models agree naturally for module categories.

`CategoryTheory.Abelian.Ext` is the derived-category model used by the depth facade, whereas
`Ext` is the older projective-resolution model used by `localCohomology`.  The displayed
family of isomorphisms is contravariantly natural in the first module and covariantly natural
in the second, so it can be transported through the ideal-power diagram defining local
cohomology. -/
theorem abelianExtIsoRootExt {R : Type u} [CommRing R]
    (i : ℕ) :
    Nonempty
      { e : ∀ X Y : ModuleCat R,
          ModuleCat.of R (CategoryTheory.Abelian.Ext X Y i) ≅
            ((_root_.Ext R (ModuleCat R) i).obj (Opposite.op X)).obj Y //
        (∀ {X₁ X₂ Y : ModuleCat R} (f : X₁ ⟶ X₂)
            (α : CategoryTheory.Abelian.Ext X₂ Y i),
          (e X₁ Y).hom.hom
              ((CategoryTheory.Abelian.Ext.mk₀ f).comp α (zero_add i)) =
            (((_root_.Ext R (ModuleCat R) i).map f.op).app Y).hom
              ((e X₂ Y).hom.hom α)) ∧
        (∀ {X Y₁ Y₂ : ModuleCat R} (g : Y₁ ⟶ Y₂)
            (α : CategoryTheory.Abelian.Ext X Y₁ i),
          (e X Y₂).hom.hom
              (α.comp (CategoryTheory.Abelian.Ext.mk₀ g) (add_zero i)) =
            (((_root_.Ext R (ModuleCat R) i).obj (Opposite.op X)).map g).hom
              ((e X Y₁).hom.hom α)) } := sorry

/-- The `I`-depth of a finite module is the least degree with nontrivial Ext from `A ⧸ I`. -/
theorem depthIsLeastExt (I : Ideal A)
    (hIM : I • (⊤ : Submodule A M) ≠ ⊤) :
    ∃ d : ℕ, I.regularSequenceDepth M = (d : ℕ∞) ∧
      IsLeast
        {i : ℕ | Nontrivial
          (CategoryTheory.Abelian.Ext (ModuleCat.of A (A ⧸ I))
            (ModuleCat.of A M) i)}
        d := sorry

/-- The `I`-depth of a finite module is the least degree with nonzero `I`-local cohomology. -/
theorem depthIsLeastLocalCohomology (I : Ideal A)
    (hIM : I • (⊤ : Submodule A M) ≠ ⊤) :
    ∃ d : ℕ, I.regularSequenceDepth M = (d : ℕ∞) ∧
      IsLeast
        {i : ℕ | ¬ CategoryTheory.Limits.IsZero
          ((localCohomology I i).obj (ModuleCat.of A M))}
        d := sorry

/-- If a finite module is annihilated by a power of `I`, its Ext into `M` is subsingleton below the `I`-depth of `M`. -/
theorem extSubsingletonOfLtDepth (I : Ideal A)
    (hIM : I • (⊤ : Submodule A M) ≠ ⊤)
    {N : Type u} [AddCommGroup N] [Module A N] [Module.Finite A N]
    (hN : Module.IsAnnihilatedByPower I N) {i : ℕ}
    (hi : (i : ℕ∞) < I.regularSequenceDepth M) :
    Subsingleton
      (CategoryTheory.Abelian.Ext (ModuleCat.of A N) (ModuleCat.of A M) i) := sorry

end Ideal
