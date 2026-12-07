module

public import Mathlib.CategoryTheory.Abelian.GrothendieckAxioms.Basic
public import ReasLib.Algebra.Homology.CochainComplex.Bounded
public import ReasLib.Algebra.Homology.HomologicalComplex.Flat
public import ReasLib.Algebra.Homology.HomologicalComplex.KFlat
public import ReasLib.Algebra.Homology.HomologicalComplex.Total.Acyclic
public import ReasLib.Algebra.Homology.HomologicalComplex.Acyclic.Colimit
public import ReasLib.CategoryTheory.Homology.DoubleComplex.TotalComparison.QuasiIso
public import Mathlib.Algebra.Homology.ShortComplex.ExactFunctor
import Mathlib.Tactic.CrossRefAttribute

/-!
# Bounded-above termwise-flat complexes

@stack 06YQ

In an abelian monoidal category with exact countable coproducts, a bounded-above cochain complex
of flat objects is K-flat.  Exact countable coproducts are the natural hypothesis for the total
complex filtration; no filtered-colimit presentation is built into this API.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory

noncomputable section

universe u v

namespace HomologicalComplex₂.Total

open ComplexShape HomologicalComplex

/-- Exact columns and an upper bound on the column index imply acyclicity of the direct-sum
total. The finite column windows form a degreewise split telescope, so exact countable
coproducts suffice; no exactness of sequential colimits is required. -/
theorem acyclic_of_boundedAbove_columns
    {C : Type u} [Category.{v} C] [Abelian C]
    [HasCountableCoproducts C] [CountableAB4 C]
    (A : HomologicalComplex₂ C (up ℤ) (up ℤ))
    [A.HasTotal (up ℤ)] (b : ℤ)
    (hbound : ∀ p : ℤ, b < p → IsZero (A.X p))
    (hcol : ∀ p : ℤ, (A.X p).Acyclic) :
    (A.total (up ℤ)).Acyclic := by
  letI (B : HomologicalComplex₂ C (up ℤ) (up ℤ)) : B.HasTotal (up ℤ) :=
    fun _ ↦ inferInstance
  let Z : HomologicalComplex₂ C (up ℤ) (up ℤ) := HomologicalComplex.zero
  have hzcol (p : ℤ) : IsZero (Z.X p) :=
    (eval (CochainComplex C ℤ) (up ℤ) p).map_isZero
      (HomologicalComplex.isZero_zero : IsZero Z)
  have hz : (Z.total (up ℤ)).Acyclic := by
    apply acyclic_of_isZero
    rw [IsZero.iff_id_eq_zero]
    apply HomologicalComplex.Hom.ext
    funext n
    apply total.hom_ext
    intro p q h
    exact ((eval C (up ℤ) q).map_isZero (hzcol p)).eq_of_src _ _
  have hwindow (N : ℕ) : (NonpositiveTelescope.windowTotal A N).Acyclic := by
    let W := NonpositiveTelescope.window A N
    have hwbound : ∀ p : ℤ, p < -(N : ℤ) ∨ b < p → IsZero (W.X p) := by
      intro p hp
      by_cases hactive : -(N : ℤ) ≤ p
      · exact (hbound p (hp.resolve_left (not_lt_of_ge hactive))).of_iso
          (ColumnTruncation.activeIso A (-(N : ℤ)) p hactive)
      · exact ColumnTruncation.isZero_X A (-(N : ℤ)) p (lt_of_not_ge hactive)
    have hwcol (p : ℤ) : (W.X p).Acyclic := by
      by_cases hactive : -(N : ℤ) ≤ p
      · exact fun n ↦ (hcol p n).of_iso
          (ColumnTruncation.activeIso A (-(N : ℤ)) p hactive).symm
      · exact acyclic_of_isZero _
          (ColumnTruncation.isZero_X A (-(N : ℤ)) p (lt_of_not_ge hactive))
    let f : W ⟶ Z := 0
    have hf (p : ℤ) : QuasiIso (f.f p) := by
      rw [quasiIso_iff]
      intro n
      exact (quasiIsoAt_iff_exactAt (f.f p) n (hwcol p n)).2
        (acyclic_of_isZero _ (hzcol p) n)
    haveI := Map.quasiIso_of_columnBounds (-(N : ℤ)) b hwbound
      (fun p _ ↦ hzcol p) f hf
    exact fun n ↦ (exactAt_iff_of_quasiIsoAt (total.map f (up ℤ)) n).2 (hz n)
  have hsum : (NonpositiveTelescope.sum A).Acyclic :=
    HomologicalComplex.Acyclic.coproduct_of_exact _ hwindow
  have hdelta : QuasiIso (NonpositiveTelescope.delta A) := by
    rw [quasiIso_iff]
    intro n
    exact (quasiIsoAt_iff_exactAt _ n (hsum n)).2 (hsum n)
  exact (NonpositiveTelescope.shortExact A).acyclic_X₃ hdelta

end HomologicalComplex₂.Total

namespace HomologicalComplex.IsTermwiseFlat

section


variable {C : Type u} [Category.{v} C] [Abelian C]
variable [MonoidalCategory C] [MonoidalPreadditive C]
variable [HasCountableCoproducts C] [CountableAB4 C]

/-- A bounded-above termwise-flat cochain complex is K-flat when countable coproducts are exact. -/
@[stacks 06YQ "categorical form"]
theorem isKFlat_of_boundedAbove {K : CochainComplex C ℤ}
    (hFlat : HomologicalComplex.IsTermwiseFlat K)
    (hbounded : CochainComplex.minus C K) :
    K.IsKFlat := by
  obtain ⟨b, hb⟩ := hbounded
  letI := hb
  intro M _ hM
  let A := (((curriedTensor C).mapBifunctorHomologicalComplex
    (ComplexShape.up ℤ) (ComplexShape.up ℤ)).obj M).obj K
  have hbound (q : ℤ) (hq : b < q) : IsZero (A.flip.X q) := by
    rw [IsZero.iff_id_eq_zero]
    ext p
    exact ((CategoryTheory.MonoidalCategory.tensorLeft (M.X p)).map_isZero
      (CochainComplex.isZero_of_isStrictlyLE K b q)).eq_of_src _ _
  have hcol (q : ℤ) : (A.flip.X q).Acyclic := by
    letI := hFlat q
    let F := CategoryTheory.MonoidalCategory.tensorRight (K.X q)
    letI : F.PreservesHomology := Functor.preservesHomologyOfExact F
    intro p
    apply ((A.flip.X q).exactAt_iff' (p - 1) p (p + 1)
      ((ComplexShape.up ℤ).prev_eq' (by change p - 1 + 1 = p; omega))
      ((ComplexShape.up ℤ).next_eq' rfl)).2
    exact ((M.exactAt_iff' (p - 1) p (p + 1)
      ((ComplexShape.up ℤ).prev_eq' (by change p - 1 + 1 = p; omega))
      ((ComplexShape.up ℤ).next_eq' rfl)).1 (hM p)).map F
  have htotal := HomologicalComplex₂.Total.acyclic_of_columns_boundedAbove
    A.flip b hbound hcol
  exact fun n ↦ (htotal n).of_iso (A.totalFlipIso (ComplexShape.up ℤ))

end


end HomologicalComplex.IsTermwiseFlat
