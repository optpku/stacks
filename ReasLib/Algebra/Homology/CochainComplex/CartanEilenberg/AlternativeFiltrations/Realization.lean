module

public import ReasLib.Algebra.Homology.CochainComplex.CartanEilenberg.FilteredDerivedTotal
public import ReasLib.Algebra.Homology.CochainComplex.CartanEilenberg.AssociatedDerivedPages
public import ReasLib.Algebra.Homology.CochainComplex.CartanEilenberg.SpectralSequence
public import ReasLib.Algebra.Homology.CochainComplex.Filtration.Stupid
public import ReasLib.Algebra.Homology.CochainComplex.Filtration.Truncation
public import ReasLib.CategoryTheory.Functor.Derived.SpectralSequence
public import ReasLib.CategoryTheory.Abelian.Injective.Enough
public import ReasLib.CategoryTheory.DerivedCategory.Functor.Bounded.DefinedAt.Value
public import ReasLib.CategoryTheory.Functor.Derived.PointwiseValue.Bounds
public import ReasLib.CategoryTheory.Functor.Derived.ComputesAt.KInjective.Bounded.Global
public import ReasLib.CategoryTheory.Filtration.Derived.LeftExact.SpectralSequence.Realization.Forget
public import ReasLib.CategoryTheory.Filtration.Derived.RightDerived.SpectralSequence.Stupid
public import ReasLib.CategoryTheory.Filtration.Derived.RightDerived.SpectralSequence.Truncation
public import ReasLib.CategoryTheory.Homology.SpectralSequence.Bounded
public import ReasLib.CategoryTheory.Homology.SpectralSequence.Comparison
public import ReasLib.CategoryTheory.Homology.SpectralSequence.FromPage
import Mathlib.Tactic.CrossRefAttribute

/-!
# Alternative Filtration Realizations for Cartan--Eilenberg Spectral Sequences

This owner leaf contains the chosen stupid-filtration and canonical-truncation realizations.
Their comparison objects are organized in the sibling `First` and `Second` leaves.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits ComplexShape HomologicalComplex₂
open DerivedCategory.TStructure

noncomputable section

universe w v₁ v₂ v₃ u₁ u₂ u₃

namespace CochainComplex.CartanEilenbergResolution.SpectralSequence

variable {A : Type u₁} {B : Type u₂}
  [Category.{v₁} A] [Category.{v₂} B]
  [Abelian A] [Abelian B]
  [HasDerivedCategory.{w} B]
variable {E : Type u₃} [Category.{v₃} E]

namespace Stupid

variable [HasInjectiveResolutions A]

/-- A chosen right-derived realization of the stupid filtration of the source complex.
It retains a strict finite filtered-injective resolution and its association, rather than only
the first-page and abutment formulas. The source filtration has stages `σ≥p(K)`; its comparison
with brutal truncation is owned by `CochainComplex.StupidFiltration`. -/
@[stacks 015X "stupid-filtration spectral-sequence realization"]
structure Realization
    (T : A ⥤ B) [T.Additive] [PreservesFiniteLimits T]
    [T.toBoundedBelowDerived.HasRightDerivedFunctor
      (HomotopyCategory.Plus.quasiIso A)]
    (Q : HomotopyCategory.Plus A ⥤ E)
    [Q.IsLocalization (HomotopyCategory.Plus.quasiIso A)]
    (K : CochainComplex.Plus A)
    extends toDerivedRealization :
      CategoryTheory.Functor.RightDerived.SpectralSequence.Realization T Q K where
  /-- The bounded-below source with its degreewise finite filtration. -/
  source : CochainComplex.Plus (DecreasingFilteredObject.Finite.category A)
  /-- The source is exactly the stupid filtration of `K`, including its differential. -/
  source_eq :
    (DecreasingFilteredObject.Finite.CochainComplex.inclusion A).obj source.obj = K.obj.stupidFiltration
  /-- The explicit strict filtered-injective right-derived construction on this source. -/
  original : CategoryTheory.DecreasingFilteredObject.Finite.RightDerived.SpectralSequence.Realization
    (CategoryTheory.LeftExactFunctor.of T) source
  /-- Forgetting construction-specific data recovers the selected filtered complex, sequence,
  and concrete association, as well as its boundedness and convergence. -/
  original_eq : original.toFilteredRealization = toDerivedRealization.toRealization
  /-- The first-page entry computes the right derived functor of the source term. -/
  pageOneIso : ∀ (p : ℤ) (q : ℕ),
    (sequence.page 1).X (p, Int.ofNat q) ≅ (T.rightDerived q).obj (K.obj.X p)
  /-- The first-page comparison identifies the differential with the derived source
  differential. -/
  pageOneCommSq : ∀ (p : ℤ) (q : ℕ),
    CommSq
      ((sequence.page 1).d (p, Int.ofNat q) (p + 1, Int.ofNat q))
      (pageOneIso p q).hom
      (pageOneIso (p + 1) q).hom
      ((T.rightDerived q).map (K.obj.d p (p + 1)))

namespace Realization

/-- The first page vanishes in negative rows: the source graded piece at `p` is concentrated
in degree `p`, and right derivation preserves its lower cohomological bound. -/
@[stacks 015X "negative rows of the stupid-filtration first page"]
theorem pageOneIsZero
    {T : A ⥤ B} [T.Additive] [PreservesFiniteLimits T]
    [T.toBoundedBelowDerived.HasRightDerivedFunctor
      (HomotopyCategory.Plus.quasiIso A)]
    {Q : HomotopyCategory.Plus A ⥤ E}
    [Q.IsLocalization (HomotopyCategory.Plus.quasiIso A)]
    {K : CochainComplex.Plus A} (S : Realization T Q K)
    (p q : ℤ) (hq : q < 0) : IsZero ((S.sequence.page 1).X (p, q)) := by
  let L := CategoryTheory.DecreasingFilteredObject.Finite.RightDerived.SpectralSequence.gradedPieceComplex
    S.source p
  have hL : L.obj.IsStrictlyGE p := by
    rw [CochainComplex.isStrictlyGE_iff]
    intro n hn
    change IsZero
      ((((DecreasingFilteredObject.Finite.CochainComplex.inclusion A).obj S.source.obj).gradedPiece p).X n)
    rw [S.source_eq]
    change IsZero (cokernel (((K.obj.stupidFiltration).X n).filtration.succInclusion p))
    apply IsZero.of_epi (cokernel.π _)
    exact CochainComplex.StupidFiltration.termIsZero_of_lt K.obj p n hn
  let M := (HomotopyCategory.Plus.quotient A).obj L
  letI hdefined := Functor.RightDerived.DefinedAt.ofBoundedBelow T M
  letI : Functor.RightDerived.DefinedAt (Functor.Homotopy.toDerived T)
      (HomotopyCategory.quasiIso A (up ℤ))
      ((HomotopyCategory.quotient A (up ℤ)).obj L.obj) := by
    simpa only [M, HomotopyCategory.Plus.quotient_obj_obj] using hdefined
  have hbound := Functor.RightDerived.Value.isGE T L.obj p (by
    letI := hL
    infer_instance)
  letI : (Functor.RightDerived.Value.obj (Functor.Homotopy.toDerived T)
      (HomotopyCategory.quasiIso A (up ℤ)) M.obj).IsGE p := by
    simpa only [M, HomotopyCategory.Plus.quotient_obj_obj] using hbound
  have hzero := DerivedCategory.isZero_of_isGE
    (Functor.RightDerived.Value.obj (Functor.Homotopy.toDerived T)
      (HomotopyCategory.quasiIso A (up ℤ)) M.obj) p (p + q) (by omega)
  have hgraded : IsZero
      (CategoryTheory.DecreasingFilteredObject.Finite.RightDerived.SpectralSequence.PageOne.obj
        (CategoryTheory.LeftExactFunctor.of T) S.source p q) :=
    hzero.of_iso ((DerivedCategory.homologyFunctor B (p + q)).mapIso
      (Functor.RightDerived.Value.boundedBelowIso T M))
  have hsequence : S.original.sequence = S.sequence :=
    congrArg (fun R : FilteredComplex.SpectralSequence.Realization (C := B) => R.sequence)
      S.original_eq
  rw [← hsequence]
  exact hgraded.of_iso (S.original.pageOneIso p q)

end Realization

/-- Lemma 13.26.15 (`015X`): the stupid filtration admits a chosen realization with its
derived-functor first-page formula. -/
@[stacks 015X "stupid-filtration construction"]
theorem nonempty
    (T : A ⥤ B) [T.Additive] [PreservesFiniteLimits T]
    [T.toBoundedBelowDerived.HasRightDerivedFunctor
      (HomotopyCategory.Plus.quasiIso A)]
    (Q : HomotopyCategory.Plus A ⥤ E)
    [Q.IsLocalization (HomotopyCategory.Plus.quasiIso A)]
    (K : CochainComplex.Plus A) : Nonempty (Realization T Q K) := sorry

end Stupid

namespace Truncation

variable [HasInjectiveResolutions A] [HasDerivedCategory.{w} A]

/-- A canonical-truncation realization retaining the original filtered sequence and its
standard renumbering. The displayed sequence begins at `E₂`; its original sequence begins at
`E₀` and has the truncation formula on `E₁` (Stacks `015X`). -/
@[stacks 015X "truncation-filtration spectral-sequence realization"]
structure Realization
    (T : A ⥤ B) [T.Additive] [T.PreservesMonomorphisms]
    [Functor.RightDerived.KInjective.HasDerived T]
    [T.toBoundedBelowDerived.HasRightDerivedFunctor
      (HomotopyCategory.Plus.quasiIso A)]
    (Q : HomotopyCategory.Plus A ⥤ E)
    [Q.IsLocalization (HomotopyCategory.Plus.quasiIso A)]
    (K : CochainComplex.Plus A) where
  /-- The right-derived realization of the source canonical truncation filtration. -/
  canonical :
    CategoryTheory.FilteredComplex.RightDerived.SpectralSequence.Truncation.Realization T
      ((DerivedCategory.Q : CochainComplex A ℤ ⥤ DerivedCategory A).obj K.obj)
  /-- The bounded-below abutment presentation of the original filtered sequence. -/
  toDerivedRealization :
    CategoryTheory.Functor.RightDerived.SpectralSequence.Realization T Q K
  /-- Both presentations retain the same filtered model. -/
  canonical_filtered_eq : canonical.filtered = toDerivedRealization.filtered
  /-- The bounded-below presentation retains the original, unrenumbered sequence. -/
  canonical_original_eq : canonical.original.sequence = toDerivedRealization.sequence

namespace Realization

variable {T : A ⥤ B} [T.Additive] [T.PreservesMonomorphisms]
  [Functor.RightDerived.KInjective.HasDerived T]
  [T.toBoundedBelowDerived.HasRightDerivedFunctor
    (HomotopyCategory.Plus.quasiIso A)]
  {Q : HomotopyCategory.Plus A ⥤ E}
  [Q.IsLocalization (HomotopyCategory.Plus.quasiIso A)]
  {K : CochainComplex.Plus A}

/-- The filtered right-derived model of the canonical truncation filtration. -/
noncomputable abbrev canonicalFiltered (S : Realization T Q K) : FilteredComplex B :=
  S.canonical.filtered

/-- The original associated sequence before page-and-bidegree renumbering. -/
noncomputable abbrev originalSequence (S : Realization T Q K) :
    CohomologicalSpectralSequence B 0 :=
  S.canonical.original.sequence

/-- The displayed sequence uses the canonical owner's deterministic renumbering. -/
noncomputable abbrev sequence (S : Realization T Q K) : E₂CohomologicalSpectralSequence B :=
  S.canonical.sequence

/-- Alias exposing the renumbering explicitly. -/
noncomputable abbrev renumberedSequence (S : Realization T Q K) :
    E₂CohomologicalSpectralSequence B := S.sequence

/-- The displayed sequence is definitionally the standard renumbering of the original one. -/
theorem canonical_renumbering_eq (S : Realization T Q K) :
    S.sequence = CohomologicalSpectralSequence.Renumber.fromZero S.originalSequence := rfl

/-- The second-page formula is transported from the canonical truncation realization using
localization's canonical cohomology comparison; it is not additional realization data. -/
noncomputable def pageTwoIso (S : Realization T Q K) (p : ℕ) (q : ℤ) :
    (S.sequence.page 2).X (Int.ofNat p, q) ≅ (T.rightDerived p).obj (K.obj.homology q) :=
  S.canonical.pageTwoIso p q ≪≫
    (T.rightDerived p).mapIso ((DerivedCategory.homologyFunctorFactors A q).app K.obj)

end Realization

/-- Lemma 13.26.15 (`015X`): the canonical truncation filtration admits a chosen realization
with its derived-functor second-page formula. -/
@[stacks 015X "truncation-filtration construction"]
theorem nonempty
    (T : A ⥤ B) [T.Additive] [PreservesFiniteLimits T]
    [T.PreservesMonomorphisms] [Functor.RightDerived.KInjective.HasDerived T]
    [T.toBoundedBelowDerived.HasRightDerivedFunctor
      (HomotopyCategory.Plus.quasiIso A)]
    (Q : HomotopyCategory.Plus A ⥤ E)
    [Q.IsLocalization (HomotopyCategory.Plus.quasiIso A)]
    (K : CochainComplex.Plus A) : Nonempty (Realization T Q K) := sorry

end Truncation

end CochainComplex.CartanEilenbergResolution.SpectralSequence
