module

public import ReasLib.CategoryTheory.DerivedCategory.Ext.SpectralSequence.Filtered
public import ReasLib.CategoryTheory.DerivedCategory.Bounded
public import ReasLib.CategoryTheory.Filtration.Complex.SpectralSequence.Renumbering
public import ReasLib.CategoryTheory.Homology.SpectralSequence.Bounded.FromZero
public import ReasLib.Algebra.Homology.CochainComplex.Filtration.Truncation
public import ReasLib.Algebra.Homology.CochainComplex.Filtration.Stupid
public import ReasLib.CategoryTheory.Filtration.Complex.KInjective
public import Mathlib.Algebra.Homology.HomotopyCategory.HomComplex
import Mathlib.Tactic.CrossRefAttribute

/-!
# Target Hyper-Ext Spectral Sequences

@stack 0G1Y
@stack 0AVH
@stack 0AVI

Target-side specializations of filtered extension spectral sequences to truncation and stupid
filtrations, including their canonical page-and-bidegree renumbering.
-/

@[expose] public section

open CategoryTheory Limits Pretriangulated ShiftedHom
open scoped DerivedExt

noncomputable section

universe t w v u

namespace CategoryTheory.DerivedCategory.Ext.Target

section Derived

variable {A : Type u} [Category.{v} A] [Abelian A]
  [HasDerivedCategory.{t} A]

/-- Embed the terms of a representative into the derived category in degree zero.
This fully faithful additive embedding lets the Hom model use the same Hom universe as Ext. -/
abbrev homModelRepresentative (C : CochainComplex A ℤ) :
    CochainComplex (DerivedCategory A) ℤ :=
  ((DerivedCategory.singleFunctor A 0).mapHomologicalComplex (ComplexShape.up ℤ)).obj C

/-- A filtered Hom model in the sense of Remark 0G1X. The witnesses are a representative
of the source and a filtered K-injective resolution of the target filtration. The underlying
and stage complexes are identified with their actual Hom complexes, compatibly with the
stage inclusions. No boundedness or convergence property is part of this relation.

The termwise degree-zero embedding is fully faithful, so its Hom complex is the usual
`Hom^•(C, J)` with coefficients in the Hom universe of the derived category. -/
def IsHomModel (M : DerivedCategory A) (L : FilteredComplex A)
    (F : FilteredComplex AddCommGrpCat.{t}) : Prop :=
  ∃ (C : CochainComplex A ℤ) (R : FilteredComplex.KInjectiveResolution L),
    Nonempty (DerivedCategory.Q.obj C ≅ M) ∧
    ∃ (e : F.underlying ≅
      CochainComplex.HomComplex (homModelRepresentative C)
        (homModelRepresentative R.complex.underlying))
      (s : ∀ p : ℤ, F.stage p ≅
        CochainComplex.HomComplex (homModelRepresentative C)
          (homModelRepresentative (R.complex.stage p))),
      ∀ (p n i j : ℤ) (hij : i + n = j) (z : (F.stage p).X n),
        CochainComplex.HomComplex.Cochain.v
          ((e.hom.f n).hom (((F.stageInclusion p).f n).hom z)) i j hij =
        CochainComplex.HomComplex.Cochain.v (((s p).hom.f n).hom z) i j hij ≫
          (DerivedCategory.singleFunctor A 0).map ((R.complex.stageInclusion p).f j)

namespace Truncation

/-- The first-page form of the hyper-Ext spectral sequence obtained from the canonical
truncation filtration of the target. -/
@[stacks 0G1Y "target truncation spectral sequence"]
structure IsSpectralSequence (M K : DerivedCategory A)
    (F : FilteredComplex AddCommGrpCat.{t})
    (E : CohomologicalSpectralSequence AddCommGrpCat.{t} 0) : Prop
    extends FilteredComplex.SpectralSequence.Realizes F E
      (fun n => addCommGrp M K n) where
  /-- Before renumbering, `E₁^{p,q} = Ext⁽2p+q⁾(M, H^{-p}(K))`. -/
  pageOne : ∀ p q : ℤ,
    Nonempty ((E.page 1).X (p, q) ≅
      addCommGrp M (cohomologyObject K (-p)) (2 * p + q))
  /-- The filtered complex is the Hom model of the actual canonical truncation filtration
  of a representative of `K`. -/
  model : ∃ L : CochainComplex A ℤ,
    Nonempty (DerivedCategory.Q.obj L ≅ K) ∧ IsHomModel M L.truncationFiltration F

namespace IsSpectralSequence

/-- The truncation Hom model is bounded under the standard `D^-`/`D^+` hypotheses. -/
theorem bounded {M K : DerivedCategory A}
    {F : FilteredComplex AddCommGrpCat.{t}}
    {E : CohomologicalSpectralSequence AddCommGrpCat.{t} 0}
    (h : IsSpectralSequence M K F E)
    (hM : IsBoundedAbove M) (hK : IsBoundedBelow K) :
    CohomologicalSpectralSequence.IsBoundedFromZero E := sorry

/-- The truncation Hom model converges under the standard `D^-`/`D^+` hypotheses. -/
theorem converges {M K : DerivedCategory A}
    {F : FilteredComplex AddCommGrpCat.{t}}
    {E : CohomologicalSpectralSequence AddCommGrpCat.{t} 0}
    (h : IsSpectralSequence M K F E)
    (hM : IsBoundedAbove M) (hK : IsBoundedBelow K) :
    FilteredComplex.Cohomology.Convergence.Converges F E := sorry

end IsSpectralSequence

/-- Remark 19.13.9 (1): the canonical truncation filtration gives the unrenumbered first-page
hyper-Ext spectral sequence. -/
@[stacks 0G1Y "truncation filtration"]
theorem existsSpectralSequence [IsGrothendieckAbelian.{w} A]
    (M K : DerivedCategory A) :
    ∃ (F : FilteredComplex AddCommGrpCat.{t})
      (E : CohomologicalSpectralSequence AddCommGrpCat.{t} 0),
      IsSpectralSequence M K F E := sorry

end Truncation

namespace Cohomology

/-- The representation-independent, renumbered hyper-Ext spectral sequence whose second page
is expressed using the cohomology objects of the target.  The old and new spectral sequences
are related by the canonical simultaneous page and bidegree renumbering. -/
@[stacks 0G1Y, stacks 0AVH "target cohomology spectral sequence"]
structure IsSpectralSequence (M K : DerivedCategory A)
    (F : FilteredComplex AddCommGrpCat.{t})
    (E : CohomologicalSpectralSequence AddCommGrpCat.{t} 0)
    (E' : E₂CohomologicalSpectralSequence AddCommGrpCat.{t}) : Prop where
  /-- The unrenumbered sequence is the truncation-filtration Ext spectral sequence. -/
  truncation : Truncation.IsSpectralSequence M K F E
  /-- The new sequence is the page-and-bidegree renumbering of the old sequence beginning at
  its first page. -/
  renumbering : CohomologicalSpectralSequence.Renumber.IsFromZero E E'

namespace IsSpectralSequence

/-- The target cohomology model realizes its Ext abutment while retaining the original spectral
sequence and its renumbering relation. -/
@[stacks 0G1Y, stacks 0AVH "renumbered target realization"]
theorem realizesViaRenumbering {M K : DerivedCategory A}
    {F : FilteredComplex AddCommGrpCat.{t}}
    {E : CohomologicalSpectralSequence AddCommGrpCat.{t} 0}
    {E' : E₂CohomologicalSpectralSequence AddCommGrpCat.{t}}
    (h : IsSpectralSequence M K F E E') :
    FilteredComplex.SpectralSequence.RealizesViaRenumbering F E E'
      (fun n => addCommGrp M K n) :=
  ⟨h.truncation.toRealizes, h.renumbering⟩

/-- The standard `D^-`/`D^+` hypotheses imply boundedness of the renumbered target sequence. -/
@[stacks 0G1Y, stacks 0AVH "renumbered target boundedness"]
theorem bounded {M K : DerivedCategory A}
    {F : FilteredComplex AddCommGrpCat.{t}}
    {E : CohomologicalSpectralSequence AddCommGrpCat.{t} 0}
    {E' : E₂CohomologicalSpectralSequence AddCommGrpCat.{t}}
    (h : IsSpectralSequence M K F E E')
    (hM : IsBoundedAbove M) (hK : IsBoundedBelow K) :
    E'.IsBounded :=
  h.renumbering.isBounded
    (by
      intro n
      refine (h.truncation.bounded hM hK n).subset ?_
      intro p hp
      change ¬ IsZero ((E.page 1).X (p, n - p)) at hp
      change ¬ IsZero ((E.page 0).X (p, n - p))
      intro hzero
      exact hp (CohomologicalSpectralSequence.Page.isZero_of_initial E hzero (by omega)))

/-- Under the standard boundedness hypotheses, the retained original target sequence converges
and renumbers to the displayed `E₂`-sequence. -/
@[stacks 0G1Y, stacks 0AVH "indexed renumbered target convergence"]
theorem convergesViaRenumbering {M K : DerivedCategory A}
    {F : FilteredComplex AddCommGrpCat.{t}}
    {E : CohomologicalSpectralSequence AddCommGrpCat.{t} 0}
    {E' : E₂CohomologicalSpectralSequence AddCommGrpCat.{t}}
    (h : IsSpectralSequence M K F E E')
    (hM : IsBoundedAbove M) (hK : IsBoundedBelow K) :
    FilteredComplex.Cohomology.Convergence.ConvergesViaRenumbering F E E' :=
  ⟨h.truncation.converges hM hK, h.renumbering⟩

/-- Under the standard boundedness hypotheses, the renumbered target spectral sequence
converges through its truncation-filtration presentation. -/
@[stacks 0G1Y, stacks 0AVH "renumbered target convergence"]
theorem convergesAfterRenumbering {M K : DerivedCategory A}
    {F : FilteredComplex AddCommGrpCat.{t}}
    {E : CohomologicalSpectralSequence AddCommGrpCat.{t} 0}
    {E' : E₂CohomologicalSpectralSequence AddCommGrpCat.{t}}
    (h : IsSpectralSequence M K F E E')
    (hM : IsBoundedAbove M) (hK : IsBoundedBelow K) :
    FilteredComplex.Cohomology.Convergence.ConvergesAfterRenumbering F E' :=
  ⟨E, h.convergesViaRenumbering hM hK⟩

/-- The second page of a target truncation renumbering is
`E₂^{i,j} = Ext⁽i⁾(M, H^j(K))`. -/
@[stacks 0G1Y, stacks 0AVH "renumbered target second page"]
theorem pageTwo {M K : DerivedCategory A}
    {F : FilteredComplex AddCommGrpCat.{t}}
    {E : CohomologicalSpectralSequence AddCommGrpCat.{t} 0}
    {E' : E₂CohomologicalSpectralSequence AddCommGrpCat.{t}}
    (h : IsSpectralSequence M K F E E') (i j : ℤ) :
    Nonempty ((E'.page 2).X (i, j) ≅ addCommGrp M (cohomologyObject K j) i) := sorry

end IsSpectralSequence

/-- Remark 19.13.9 (2): the renumbered hyper-Ext spectral sequence depends only on the two
derived objects and has second page `Ext⁽i⁾(M, H^j(K))`. -/
@[stacks 0G1Y, stacks 0AVH "renumbered cohomology spectral sequence"]
theorem existsSpectralSequence [IsGrothendieckAbelian.{w} A]
    (M K : DerivedCategory A) :
    ∃ (F : FilteredComplex AddCommGrpCat.{t})
      (E : CohomologicalSpectralSequence AddCommGrpCat.{t} 0)
      (E' : E₂CohomologicalSpectralSequence AddCommGrpCat.{t}),
      IsSpectralSequence M K F E E' := sorry

end Cohomology

namespace Stupid

/-- The Ext spectral sequence attached to the stupid filtration of a target cochain complex. -/
@[stacks 0G1Y, stacks 0AVI "target stupid-filtration spectral sequence"]
structure IsSpectralSequence (M : DerivedCategory A) (K : CochainComplex A ℤ)
    (F : FilteredComplex AddCommGrpCat.{t})
    (E : CohomologicalSpectralSequence AddCommGrpCat.{t} 0) : Prop
    extends FilteredComplex.SpectralSequence.Realizes F E
      (fun n => addCommGrp M (DerivedCategory.Q.obj K) n) where
  /-- The first page is `E₁^{p,q} = Ext⁽q⁾(M, K^p)`. -/
  pageOne : ∀ p q : ℤ,
    Nonempty ((E.page 1).X (p, q) ≅ addCommGrp M (termObject K p) q)
  /-- The filtered complex is the Hom model of the actual stupid filtration of `K`. -/
  model : IsHomModel M K.stupidFiltration F

namespace IsSpectralSequence

/-- The stupid-filtration Hom model is bounded for a bounded-above source and a
bounded-below target complex. -/
theorem bounded {M : DerivedCategory A} {K : CochainComplex A ℤ}
    {F : FilteredComplex AddCommGrpCat.{t}}
    {E : CohomologicalSpectralSequence AddCommGrpCat.{t} 0}
    (h : IsSpectralSequence M K F E)
    (hM : IsBoundedAbove M) (hK : ∃ n : ℤ, K.IsStrictlyGE n) :
    CohomologicalSpectralSequence.IsBoundedFromZero E := sorry

/-- The stupid-filtration Hom model converges under the same boundedness hypotheses. -/
theorem converges {M : DerivedCategory A} {K : CochainComplex A ℤ}
    {F : FilteredComplex AddCommGrpCat.{t}}
    {E : CohomologicalSpectralSequence AddCommGrpCat.{t} 0}
    (h : IsSpectralSequence M K F E)
    (hM : IsBoundedAbove M) (hK : ∃ n : ℤ, K.IsStrictlyGE n) :
    FilteredComplex.Cohomology.Convergence.Converges F E := sorry

end IsSpectralSequence

/-- Remark 19.13.9 (3): the stupid filtration of a bounded-below target complex produces the
first-page spectral sequence `E₁^{p,q} = Ext⁽q⁾(M, K^p)`. -/
@[stacks 0G1Y, stacks 0AVI "stupid filtration"]
theorem existsSpectralSequence [IsGrothendieckAbelian.{w} A]
    (M : DerivedCategory A) (K : CochainComplex A ℤ) :
    ∃ (F : FilteredComplex AddCommGrpCat.{t})
      (E : CohomologicalSpectralSequence AddCommGrpCat.{t} 0),
      IsSpectralSequence M K F E := sorry

end Stupid

end Derived

end CategoryTheory.DerivedCategory.Ext.Target
