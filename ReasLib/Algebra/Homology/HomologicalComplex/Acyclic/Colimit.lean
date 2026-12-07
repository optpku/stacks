module

public import Mathlib.Algebra.Homology.HomologicalComplexLimits
public import Mathlib.Algebra.Homology.ShortComplex.HomologicalComplex
public import Mathlib.Algebra.Homology.ShortComplex.FunctorEquivalence
public import Mathlib.CategoryTheory.Abelian.GrothendieckAxioms.Basic
public import Mathlib.CategoryTheory.Abelian.GrothendieckAxioms.Colim
import Mathlib.Tactic.CrossRefAttribute

/-!
# Exact colimits of acyclic complexes

This file records the shape-polymorphic fact that an exact colimit of acyclic homological
complexes is acyclic.  It is independent of K-flatness and of any particular coefficient
category.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits

noncomputable section

universe u v uI vI w

namespace HomologicalComplex.Acyclic

section

variable {C : Type u} [Category.{v} C] [Abelian C]
variable {I : Type uI} [Category.{vI} I]
variable [HasColimitsOfShape I C] [HasExactColimitsOfShape I C]
variable {ι : Type w} {c : ComplexShape ι}

/-- Exact colimits preserve acyclicity of homological complexes. -/
@[stacks 06YR "acyclic exact colimits"]
theorem colimit_of_exact (F : I ⥤ HomologicalComplex C c)
    (hF : ∀ i, (F.obj i).Acyclic) :
    (colimit F).Acyclic := by
  intro n
  let D : I ⥤ ShortComplex C := F ⋙ HomologicalComplex.shortComplexFunctor C c n
  let S : ShortComplex (I ⥤ C) :=
    (ShortComplex.functorEquivalence I C).inverse.obj D
  have hS : S.Exact := by
    rw [S.exact_iff_isZero_homology]
    apply Functor.isZero
    intro i
    have hzero : IsZero ((F.obj i).homology n) :=
      (HomologicalComplex.exactAt_iff_isZero_homology (F.obj i) n).1 (hF i n)
    have e := (ShortComplex.homologyFunctorIso ((evaluation I C).obj i)).app S
    exact IsZero.of_iso hzero e.symm
  let c₁ : Cocone S.X₁ :=
    (HomologicalComplex.eval C c (c.prev n)).mapCocone (colimit.cocone F)
  let c₂ : Cocone S.X₂ :=
    (HomologicalComplex.eval C c n).mapCocone (colimit.cocone F)
  let c₃ : Cocone S.X₃ :=
    (HomologicalComplex.eval C c (c.next n)).mapCocone (colimit.cocone F)
  have hc₁ : IsColimit c₁ := isColimitOfPreserves _ (colimit.isColimit F)
  have hc₂ : IsColimit c₂ := isColimitOfPreserves _ (colimit.isColimit F)
  have hc₃ : IsColimit c₃ := isColimitOfPreserves _ (colimit.isColimit F)
  let T := Limits.colim.mapShortComplex S hc₁ c₂ c₃
    ((colimit F).sc n).f ((colimit F).sc n).g
    (fun i ↦ by
      change _ ≫ (colimit F).d (c.prev n) n = _ ≫ _
      exact (colimit.ι F i).comm _ _)
    (fun i ↦ by
      change _ ≫ (colimit F).d n (c.next n) = _ ≫ _
      exact (colimit.ι F i).comm _ _)
  have hT : T.Exact :=
    Limits.colim.exact_mapShortComplex hS hc₁ hc₂ hc₃
      ((colimit F).sc n).f ((colimit F).sc n).g
      (fun i ↦ by
        change _ ≫ (colimit F).d (c.prev n) n = _ ≫ _
        exact (colimit.ι F i).comm _ _)
      (fun i ↦ by
        change _ ≫ (colimit F).d n (c.next n) = _ ≫ _
        exact (colimit.ι F i).comm _ _)
  apply ShortComplex.exact_of_iso
    (ShortComplex.isoMk (Iso.refl _) (Iso.refl _) (Iso.refl _) (by
      simp [T, c₁, c₂, c₃, S, D]) (by
      simp [T, c₁, c₂, c₃, S, D])) hT

end

section Coproduct

variable {C : Type u} [Category.{v} C] [Abelian C]
variable {α : Type uI} {ι : Type w} {c : ComplexShape ι}

/-- Exact coproducts preserve acyclicity, including for unbounded complexes. -/
theorem coproduct_of_exact
    [HasCoproductsOfShape α C] [HasExactColimitsOfShape (Discrete α) C]
    (K : α → HomologicalComplex C c) (hK : ∀ a, (K a).Acyclic) :
    (∐ K).Acyclic := by
  exact colimit_of_exact (Discrete.functor K) (fun a ↦ hK a.as)

end Coproduct

end HomologicalComplex.Acyclic
