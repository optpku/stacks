module

public import ReasLib.CategoryTheory.DerivedCategory.Ext.SpectralSequence.Filtered
public import ReasLib.CategoryTheory.DerivedCategory.Bounded
public import Mathlib.Algebra.Homology.HomotopyCategory.KInjective
public import Mathlib.Algebra.Homology.Embedding.CochainComplex
public import ReasLib.CategoryTheory.Filtration.Complex.SpectralSequence.Renumbering
public import ReasLib.CategoryTheory.Homology.SpectralSequence.Bounded.FromZero

/-!
# Source Hyper-Ext Spectral Sequences

Source-side specializations of filtered extension spectral sequences to truncation and stupid
filtrations, including their canonical page-and-bidegree renumbering.
-/

@[expose] public section

open CategoryTheory Limits Pretriangulated ShiftedHom
open scoped DerivedExt

noncomputable section

universe t w v u

namespace CategoryTheory.DerivedCategory.Ext.Source

section Derived

variable {A : Type u} [Category.{v} A] [Abelian A]
  [HasDerivedCategory.{t} A]

namespace Truncation

/-- The first-page form of the hyper-Ext spectral sequence obtained from the canonical
truncation filtration of the source. -/
@[stacks 0G20 "source truncation spectral sequence"]
structure IsSpectralSequence (M K : DerivedCategory A)
    (F : FilteredComplex AddCommGrpCat.{t})
    (E : CohomologicalSpectralSequence AddCommGrpCat.{t} 0) : Prop
    extends FilteredComplex.SpectralSequence.Realizes F E
      (fun n => addCommGrp M K n) where
  /-- Before renumbering, `E₁^{p,q} = Ext⁽2p+q⁾(H^p(M), K)`. -/
  pageOne : ∀ p q : ℤ,
    Nonempty ((E.page 1).X (p, q) ≅
      addCommGrp (cohomologyObject M p) K (2 * p + q))
  /-- A representative source and a termwise injective K-injective target identify `F`
  with the filtered Hom complex.  At stage `p`, cochains vanish on
  `τ_{≤p-1} N`, hence factor through `N / τ_{≤p-1} N` (the sign and shift of 0G1Z).
  The additive equivalences also identify the differentials, not just the graded groups. -/
  model : ∃ (N I : CochainComplex A ℤ),
    Nonempty (DerivedCategory.Q.obj N ≅ M) ∧
    Nonempty (DerivedCategory.Q.obj I ≅ K) ∧
    I.IsKInjective ∧ (∀ i : ℤ, Injective (I.X i)) ∧
    ∃ e : ∀ n : ℤ, F.underlying.X n ≃+ CochainComplex.HomComplex.Cochain N I n,
      (∀ (n : ℤ) (x : F.underlying.X n),
        e (n + 1) (F.underlying.d n (n + 1) x) =
          CochainComplex.HomComplex.δ n (n + 1) (e n x)) ∧
      (∀ (p n : ℤ) (x : F.underlying.X n),
        (∃ y : (F.stage p).X n, (F.stageInclusion p).f n y = x) ↔
          ∀ (i j : ℤ) (hij : i + n = j),
            (N.ιTruncLE (p - 1)).f i ≫ (e n x).v i j hij = 0)

namespace IsSpectralSequence

/-- Source truncation gives a bounded sequence under the `D^-`/`D^+` hypotheses. -/
@[stacks 0G20 "source truncation boundedness"]
theorem bounded {M K : DerivedCategory A}
    {F : FilteredComplex AddCommGrpCat.{t}}
    {E : CohomologicalSpectralSequence AddCommGrpCat.{t} 0}
    (h : IsSpectralSequence M K F E)
    (hM : IsBoundedAbove M) (hK : IsBoundedBelow K) :
    CohomologicalSpectralSequence.IsBounded
      (CohomologicalSpectralSequence.Page.One.ofZero E) := sorry

/-- The filtered Hom model of source truncation converges under `D^-`/`D^+`. -/
@[stacks 0G20 "source truncation convergence"]
theorem converges {M K : DerivedCategory A}
    {F : FilteredComplex AddCommGrpCat.{t}}
    {E : CohomologicalSpectralSequence AddCommGrpCat.{t} 0}
    (h : IsSpectralSequence M K F E)
    (hM : IsBoundedAbove M) (hK : IsBoundedBelow K) :
    FilteredComplex.Cohomology.Convergence.Converges F E := sorry

end IsSpectralSequence

/-- Remark 19.13.11 (1): the canonical source truncation filtration gives the unrenumbered
first-page hyper-Ext spectral sequence. -/
@[stacks 0G20 "source truncation filtration"]
theorem existsSpectralSequence [IsGrothendieckAbelian.{w} A]
    (M K : DerivedCategory A) :
    ∃ (F : FilteredComplex AddCommGrpCat.{t})
      (E : CohomologicalSpectralSequence AddCommGrpCat.{t} 0),
      IsSpectralSequence M K F E := sorry

end Truncation

namespace Cohomology

/-- The representation-independent, renumbered hyper-Ext spectral sequence whose second page
is expressed using the cohomology objects of the source.  The old and new spectral sequences
are related by the canonical simultaneous page and bidegree renumbering. -/
@[stacks 0G20 "source cohomology spectral sequence"]
structure IsSpectralSequence (M K : DerivedCategory A)
    (F : FilteredComplex AddCommGrpCat.{t})
    (E : CohomologicalSpectralSequence AddCommGrpCat.{t} 0)
    (E' : E₂CohomologicalSpectralSequence AddCommGrpCat.{t}) : Prop where
  /-- The unrenumbered sequence is the source truncation-filtration Ext spectral sequence. -/
  truncation : Truncation.IsSpectralSequence M K F E
  /-- The new sequence is the page-and-bidegree renumbering of the old sequence beginning at
  its first page. -/
  renumbering : CohomologicalSpectralSequence.Renumber.IsFromZero E E'

namespace IsSpectralSequence

/-- The source cohomology model realizes its Ext abutment while retaining the original spectral
sequence and its renumbering relation. -/
@[stacks 0G20 "renumbered source realization"]
theorem realizesViaRenumbering {M K : DerivedCategory A}
    {F : FilteredComplex AddCommGrpCat.{t}}
    {E : CohomologicalSpectralSequence AddCommGrpCat.{t} 0}
    {E' : E₂CohomologicalSpectralSequence AddCommGrpCat.{t}}
    (h : IsSpectralSequence M K F E E') :
    FilteredComplex.SpectralSequence.RealizesViaRenumbering F E E'
      (fun n => addCommGrp M K n) :=
  ⟨h.truncation.toRealizes, h.renumbering⟩

/-- The standard `D^-`/`D^+` hypotheses imply boundedness of the renumbered source sequence. -/
@[stacks 0G20 "renumbered source boundedness"]
theorem bounded {M K : DerivedCategory A}
    {F : FilteredComplex AddCommGrpCat.{t}}
    {E : CohomologicalSpectralSequence AddCommGrpCat.{t} 0}
    {E' : E₂CohomologicalSpectralSequence AddCommGrpCat.{t}}
    (h : IsSpectralSequence M K F E E')
    (hM : IsBoundedAbove M) (hK : IsBoundedBelow K) :
    E'.IsBounded :=
  h.renumbering.isBounded (h.truncation.bounded hM hK)

/-- Under the standard boundedness hypotheses, the retained original source sequence converges
and renumbers to the displayed `E₂`-sequence. -/
@[stacks 0G20 "indexed renumbered source convergence"]
theorem convergesViaRenumbering {M K : DerivedCategory A}
    {F : FilteredComplex AddCommGrpCat.{t}}
    {E : CohomologicalSpectralSequence AddCommGrpCat.{t} 0}
    {E' : E₂CohomologicalSpectralSequence AddCommGrpCat.{t}}
    (h : IsSpectralSequence M K F E E')
    (hM : IsBoundedAbove M) (hK : IsBoundedBelow K) :
    FilteredComplex.Cohomology.Convergence.ConvergesViaRenumbering F E E' :=
  ⟨h.truncation.converges hM hK, h.renumbering⟩

/-- Under the standard boundedness hypotheses, the renumbered source spectral sequence
converges through its truncation-filtration presentation. -/
@[stacks 0G20 "renumbered source convergence"]
theorem convergesAfterRenumbering {M K : DerivedCategory A}
    {F : FilteredComplex AddCommGrpCat.{t}}
    {E : CohomologicalSpectralSequence AddCommGrpCat.{t} 0}
    {E' : E₂CohomologicalSpectralSequence AddCommGrpCat.{t}}
    (h : IsSpectralSequence M K F E E')
    (hM : IsBoundedAbove M) (hK : IsBoundedBelow K) :
    FilteredComplex.Cohomology.Convergence.ConvergesAfterRenumbering F E' :=
  ⟨E, h.convergesViaRenumbering hM hK⟩

/-- The second page of a source truncation renumbering is
`E₂^{i,j} = Ext⁽i⁾(H^{-j}(M), K)`. -/
@[stacks 0G20 "renumbered source second page"]
theorem pageTwo {M K : DerivedCategory A}
    {F : FilteredComplex AddCommGrpCat.{t}}
    {E : CohomologicalSpectralSequence AddCommGrpCat.{t} 0}
    {E' : E₂CohomologicalSpectralSequence AddCommGrpCat.{t}}
    (h : IsSpectralSequence M K F E E') (i j : ℤ) :
    Nonempty ((E'.page 2).X (i, j) ≅ addCommGrp (cohomologyObject M (-j)) K i) := sorry

end IsSpectralSequence

/-- Remark 19.13.11 (2): the renumbered source hyper-Ext spectral sequence depends only on the
two derived objects and has second page `Ext⁽i⁾(H^{-j}(M), K)`. -/
@[stacks 0G20 "renumbered source cohomology spectral sequence"]
theorem existsSpectralSequence [IsGrothendieckAbelian.{w} A]
    (M K : DerivedCategory A) :
    ∃ (F : FilteredComplex AddCommGrpCat.{t})
      (E : CohomologicalSpectralSequence AddCommGrpCat.{t} 0)
      (E' : E₂CohomologicalSpectralSequence AddCommGrpCat.{t}),
      IsSpectralSequence M K F E E' := sorry

end Cohomology

namespace Stupid

/-- The Ext spectral sequence attached to the stupid filtration of a source cochain complex. -/
@[stacks 0G20 "source stupid-filtration spectral sequence"]
structure IsSpectralSequence (M : CochainComplex A ℤ) (K : DerivedCategory A)
    (F : FilteredComplex AddCommGrpCat.{t})
    (E : CohomologicalSpectralSequence AddCommGrpCat.{t} 0) : Prop
    extends FilteredComplex.SpectralSequence.Realizes F E
      (fun n => addCommGrp (DerivedCategory.Q.obj M) K n) where
  /-- The first page is `E₁^{p,q} = Ext⁽q⁾(M^{-p}, K)`. -/
  pageOne : ∀ p q : ℤ,
    Nonempty ((E.page 1).X (p, q) ≅ addCommGrp (termObject M (-p)) K q)
  /-- The filtered Hom model, using a termwise injective K-injective representative of `K`.
  At stage `p`, cochains vanish in source degrees `i ≥ -p+1`, exactly the image of
  `Hom(M / σ_{≥-p+1} M, I)` in `Hom(M,I)`. -/
  model : ∃ I : CochainComplex A ℤ,
    Nonempty (DerivedCategory.Q.obj I ≅ K) ∧
    I.IsKInjective ∧ (∀ i : ℤ, Injective (I.X i)) ∧
    ∃ e : ∀ n : ℤ, F.underlying.X n ≃+ CochainComplex.HomComplex.Cochain M I n,
      (∀ (n : ℤ) (x : F.underlying.X n),
        e (n + 1) (F.underlying.d n (n + 1) x) =
          CochainComplex.HomComplex.δ n (n + 1) (e n x)) ∧
      (∀ (p n : ℤ) (x : F.underlying.X n),
        (∃ y : (F.stage p).X n, (F.stageInclusion p).f n y = x) ↔
          ∀ (i j : ℤ) (hij : i + n = j), -p + 1 ≤ i → (e n x).v i j hij = 0)

namespace IsSpectralSequence

/-- Source stupid filtration is bounded for a bounded-above complex and `K ∈ D^+`. -/
@[stacks 0G20 "source stupid boundedness"]
theorem bounded {M : CochainComplex A ℤ} {K : DerivedCategory A}
    {F : FilteredComplex AddCommGrpCat.{t}}
    {E : CohomologicalSpectralSequence AddCommGrpCat.{t} 0}
    (h : IsSpectralSequence M K F E)
    (hM : ∃ n : ℤ, M.IsStrictlyLE n) (hK : IsBoundedBelow K) :
    CohomologicalSpectralSequence.IsBounded
      (CohomologicalSpectralSequence.Page.One.ofZero E) := sorry

/-- The stupid filtered Hom model converges for a bounded-above complex and `K ∈ D^+`. -/
@[stacks 0G20 "source stupid convergence"]
theorem converges {M : CochainComplex A ℤ} {K : DerivedCategory A}
    {F : FilteredComplex AddCommGrpCat.{t}}
    {E : CohomologicalSpectralSequence AddCommGrpCat.{t} 0}
    (h : IsSpectralSequence M K F E)
    (hM : ∃ n : ℤ, M.IsStrictlyLE n) (hK : IsBoundedBelow K) :
    FilteredComplex.Cohomology.Convergence.Converges F E := sorry

end IsSpectralSequence

/-- Remark 19.13.11 (3): the stupid filtration of a bounded-above source complex produces the
first-page spectral sequence `E₁^{p,q} = Ext⁽q⁾(M^{-p}, K)`. -/
@[stacks 0G20 "source stupid filtration"]
theorem existsSpectralSequence [IsGrothendieckAbelian.{w} A]
    (M : CochainComplex A ℤ) (K : DerivedCategory A) :
    ∃ (F : FilteredComplex AddCommGrpCat.{t})
      (E : CohomologicalSpectralSequence AddCommGrpCat.{t} 0),
      IsSpectralSequence M K F E := sorry

end Stupid

end Derived

end CategoryTheory.DerivedCategory.Ext.Source
