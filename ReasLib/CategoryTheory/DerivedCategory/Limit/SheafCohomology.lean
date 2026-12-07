module

public import Mathlib.Algebra.Category.Grp.Abelian
public import Mathlib.Algebra.Category.Grp.AB
public import Mathlib.Algebra.Homology.DerivedCategory.Ext.ExtClass
public import Mathlib.CategoryTheory.Abelian.GrothendieckCategory.EnoughInjectives
public import Mathlib.CategoryTheory.Abelian.GrothendieckCategory.HasExt
public import Mathlib.CategoryTheory.Abelian.GrothendieckAxioms.Sheaf
public import Mathlib.CategoryTheory.Sites.GlobalSections
public import Mathlib.CategoryTheory.Sites.Sheaf
public import Mathlib.Tactic.CrossRefAttribute
public import ReasLib.CategoryTheory.Abelian.GrothendieckAxioms.FunctorCategory
public import ReasLib.CategoryTheory.DerivedCategory.Limit.RightDerived
public import ReasLib.CategoryTheory.DerivedCategory.Functor.Bounded.Acyclic.Injective
public import ReasLib.CategoryTheory.DerivedCategory.Functor.Bounded.RightDerived.Degree.InjectiveResolution
public import ReasLib.CategoryTheory.DerivedCategory.Functor.Bounded.RightDerived.DeltaFunctor.Connecting
public import ReasLib.CategoryTheory.InverseSystem.Sequential
public import ReasLib.CategoryTheory.Sites.Cohomology.Derived

/-!
# Sheaf Cohomology of the Chaotic Natural-Number Site

This leaf owns the narrow bridge used for the textbook observation that a sequential inverse
limit is global sections on the chaotic site of `ℕ`.  The site-generic derived comparison lives
in `Sites/Cohomology/Derived`; this file only supplies the canonical bottom-topology equivalence
and its sequential specialization.
@stack 091A
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits

noncomputable section

namespace CategoryTheory.DerivedLimit.NaturalNumbersSite

namespace GlobalSections

#synth IsGrothendieckAbelian (SequentialInverseSystem AddCommGrpCat)
#synth EnoughInjectives (SequentialInverseSystem AddCommGrpCat)
#synth HasInjectiveResolutions (SequentialInverseSystem AddCommGrpCat)
#synth IsGrothendieckAbelian (Sheaf (⊥ : GrothendieckTopology ℕ) AddCommGrpCat)
#synth HasExt (Sheaf (⊥ : GrothendieckTopology ℕ) AddCommGrpCat)

/-- Remark 15.87.8 (1) (091A): on the chaotic site of `ℕ`, global sections of the sheaf
corresponding to a sequential inverse system are canonically its inverse limit. -/
@[stacks 091A]
noncomputable def isoLimit :
    (sheafBotEquivalence AddCommGrpCat).inverse ⋙
        Sheaf.Γ (⊥ : GrothendieckTopology ℕ) AddCommGrpCat ≅
      (lim : SequentialInverseSystem AddCommGrpCat ⥤ AddCommGrpCat) :=
  Functor.isoWhiskerLeft
      ((sheafBotEquivalence AddCommGrpCat).inverse)
      (Sheaf.ΓNatIsoLim (⊥ : GrothendieckTopology ℕ) AddCommGrpCat) ≪≫
    (Functor.associator _ _ _).symm ≪≫
    Functor.isoWhiskerRight (sheafBotEquivalence AddCommGrpCat).counitIso _ ≪≫
    Functor.leftUnitor _

end GlobalSections

namespace Comparison

attribute [local instance] HasDerivedCategory.standard

/-- The comparison can be made simultaneously in all degrees, with its degree-zero component
induced by the canonical global-sections/inverse-limit identification, and commuting with the
connecting morphisms. On the source, the connecting morphism is expressed in the canonical
bounded-derived model, using its existing comparison with ordinary right-derived functors.
On the target, it is Yoneda composition with the extension class of the short exact sequence
of sheaves, as in the definition of sheaf cohomology by `Ext`.

We state existence in `Prop`: no comparison data is selected from this deferred proof. -/
@[stacks 091A]
theorem exists_normalized_rightDerived_iso_cohomology :
    ∃ e : ∀ p : ℕ,
      DerivedLimit.rightDerived (A := AddCommGrpCat) p ≅
        (sheafBotEquivalence AddCommGrpCat).inverse ⋙
          Sheaf.functorH (⊥ : GrothendieckTopology ℕ) p,
      (∀ (A : SequentialInverseSystem AddCommGrpCat)
        (x : (Sheaf.Γ (⊥ : GrothendieckTopology ℕ) AddCommGrpCat).obj
          ((sheafBotEquivalence AddCommGrpCat).inverse.obj A)),
        (e 0).hom.app A
            (((lim : SequentialInverseSystem AddCommGrpCat ⥤ AddCommGrpCat).toRightDerivedZero.app A)
              (GlobalSections.isoLimit.hom.app A x)) =
          Sheaf.globalSectionsExtZeroEquiv (⊥ : GrothendieckTopology ℕ)
            ((sheafBotEquivalence AddCommGrpCat).inverse.obj A) x) ∧
      ∀ (S : ShortComplex (SequentialInverseSystem AddCommGrpCat))
        (hS : S.ShortExact) (p : ℕ),
        CommSq
          ((Functor.RightDerived.Bounded.degree.degreeFunctorIsoRightDerived
              (lim : SequentialInverseSystem AddCommGrpCat ⥤ AddCommGrpCat) p).hom.app S.X₃ ≫
            (e p).hom.app S.X₃)
          (Functor.RightDerived.cohomological.connecting
            (Functor.RightDerived.Bounded.functor
              (lim : SequentialInverseSystem AddCommGrpCat ⥤ AddCommGrpCat)) hS p)
          (AddCommGrpCat.ofHom
            ((hS.map_of_exact (sheafBotEquivalence AddCommGrpCat).inverse).extClass.postcomp
              (constantIntegerSheaf (⊥ : GrothendieckTopology ℕ)) (rfl : p + 1 = p + 1)))
          ((Functor.RightDerived.Bounded.degree.degreeFunctorIsoRightDerived
              (lim : SequentialInverseSystem AddCommGrpCat ⥤ AddCommGrpCat) (p + 1)).hom.app S.X₁ ≫
            (e (p + 1)).hom.app S.X₁) := sorry

/-- Remark 15.87.8 (2) (091A): the right-derived inverse-limit functor on sequential abelian
groups agrees with the sheaf cohomology functor of the associated sheaf on the chaotic site of
`ℕ`. -/
@[stacks 091A]
theorem rightDerived_iso_cohomology (p : ℕ) :
    IsIsomorphic
      (DerivedLimit.rightDerived (A := AddCommGrpCat) p)
      ((sheafBotEquivalence AddCommGrpCat).inverse ⋙
        Sheaf.functorH (⊥ : GrothendieckTopology ℕ) p) := by
  obtain ⟨e, _⟩ := exists_normalized_rightDerived_iso_cohomology
  exact ⟨e p⟩

/-- Objectwise form of the derived-limit/cohomology comparison. -/
theorem rightDerived_obj_iso_cohomology
    (A : SequentialInverseSystem AddCommGrpCat) (p : ℕ) :
    IsIsomorphic
      ((DerivedLimit.rightDerived (A := AddCommGrpCat) p).obj A)
      ((Sheaf.functorH (⊥ : GrothendieckTopology ℕ) p).obj
        ((sheafBotEquivalence AddCommGrpCat).inverse.obj A)) := by
  obtain ⟨e⟩ := rightDerived_iso_cohomology p
  exact ⟨e.app A⟩

end Comparison

end CategoryTheory.DerivedLimit.NaturalNumbersSite
