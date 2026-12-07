module

public import ReasLib.CategoryTheory.DerivedCategory.Ext.SpectralSequence.Source
public import ReasLib.CategoryTheory.DerivedCategory.Ext.SpectralSequence.Functor.Filtered
public import ReasLib.CategoryTheory.Filtration.Complex.Realization
public import ReasLib.CategoryTheory.DerivedCategory.Ext.SpectralSequence.Source.HomModel.Comparison

/-!
# Realizations of source-filtered Ext spectral sequences

The generic filtered-complex realization owns the concrete filtered model and its associated
spectral-sequence map. The constructor `of` uses the actual source Hom filtration, explicit
association data, and graded comparisons anchored to restriction of cochains.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits Pretriangulated ShiftedHom
open scoped DerivedExt

noncomputable section

universe t w v u

namespace CategoryTheory.DerivedCategory.Ext.Source

section Derived

variable {A : Type u} [Category.{v} A] [Abelian A]
  [HasDerivedCategory.{t} A]

/-- A source-filtered Ext realization, with chosen first-page and abutment comparisons. -/
@[stacks 0G1X, stacks 0G1Z]
structure Realization (M : FilteredComplex A) (K : DerivedCategory A) where
  /-- The representation-independent filtered spectral-sequence realization. -/
  original : FilteredComplex.SpectralSequence.Realization
    (C := AddCommGrpCat.{t})
  /-- The original realization has the source-filtered Ext interpretation. -/
  isSpectralSequence :
    IsSpectralSequence M K original.filtered original.sequence
  /-- A chosen first-page comparison with source Ext. -/
  pageOneIso : ∀ p q : ℤ,
    (original.sequence.page 1).X (p, q) ≅
      addCommGrp (DerivedCategory.Q.obj (M.gradedPiece (-p))) K (p + q)
  /-- A chosen comparison from the filtered-model abutment to source Ext. -/
  targetIso : ∀ n : ℤ,
    original.filtered.underlying.homology n ≅
      addCommGrp (DerivedCategory.Q.obj M.underlying) K n

namespace Realization

/-- The filtered complex underlying a source-filtered Ext realization. -/
@[stacks 0G1X, stacks 0G1Z]
noncomputable abbrev filtered {M : FilteredComplex A} {K : DerivedCategory A}
    (S : Realization M K) : FilteredComplex AddCommGrpCat.{t} :=
  S.original.filtered

/-- The spectral sequence underlying a source-filtered Ext realization. -/
@[stacks 0G1X, stacks 0G1Z]
noncomputable abbrev sequence {M : FilteredComplex A} {K : DerivedCategory A}
    (S : Realization M K) : CohomologicalSpectralSequence AddCommGrpCat.{t} 0 :=
  S.original.sequence

/-- The concrete association owned by the generic realization. -/
@[stacks 0G1X, stacks 0G1Z]
noncomputable abbrev association {M : FilteredComplex A} {K : DerivedCategory A}
    (S : Realization M K) :
    FilteredComplex.Association S.filtered S.sequence :=
  S.original.association

/-- The boundedness proof owned by the generic realization. -/
@[stacks 0G1X, stacks 0G1Z]
abbrev bounded {M : FilteredComplex A} {K : DerivedCategory A}
    (S : Realization M K) : S.sequence.IsBounded :=
  S.original.bounded

/-- The finite-filtration proof owned by the generic realization. -/
@[stacks 0G1X, stacks 0G1Z]
abbrev finite {M : FilteredComplex A} {K : DerivedCategory A}
    (S : Realization M K) : FilteredComplex.Cohomology.Filtration.IsFinite S.filtered :=
  S.original.finite

/-- The convergence proof owned by the generic realization. -/
@[stacks 0G1X, stacks 0G1Z]
abbrev converges {M : FilteredComplex A} {K : DerivedCategory A}
    (S : Realization M K) :
    FilteredComplex.Cohomology.Convergence.Converges S.filtered S.sequence :=
  S.original.converges

/-- The source-filtered Ext predicate carried by a realization. -/
@[stacks 0G1X, stacks 0G1Z]
abbrev isSpectral {M : FilteredComplex A} {K : DerivedCategory A}
    (S : Realization M K) : IsSpectralSequence M K S.filtered S.sequence :=
  S.isSpectralSequence

/-- A source-filtered Ext realization is associated to its filtered complex. -/
@[stacks 0G1X, stacks 0G1Z]
theorem isAssociated {M : FilteredComplex A} {K : DerivedCategory A}
    (S : Realization M K) :
    FilteredComplex.IsAssociated S.filtered S.sequence :=
  S.original.isAssociated

/-- The selected first-page comparison satisfies the existence assertion in the Ext predicate. -/
@[stacks 0G1X, stacks 0G1Z]
theorem pageOneIso_nonempty {M : FilteredComplex A} {K : DerivedCategory A}
    (S : Realization M K) (p q : ℤ) :
    Nonempty ((S.sequence.page 1).X (p, q) ≅
      addCommGrp (DerivedCategory.Q.obj (M.gradedPiece (-p))) K (p + q)) :=
  ⟨S.pageOneIso p q⟩

/-- The selected abutment comparison satisfies the inherited realization assertion. -/
@[stacks 0G1X, stacks 0G1Z]
theorem targetIso_nonempty {M : FilteredComplex A} {K : DerivedCategory A}
    (S : Realization M K) (n : ℤ) :
    Nonempty (S.filtered.underlying.homology n ≅
      addCommGrp (DerivedCategory.Q.obj M.underlying) K n) :=
  ⟨S.targetIso n⟩

/- The explicit conditions are arguments of this constructor.  The source predicate is kept
   source-faithful; no page-one boundedness is silently promoted to initial-page boundedness. -/
/-- Build a source Ext realization of the actual filtered Hom complex.

The target is represented by the specified K-injective complex `I`. The association and the
graded-complex comparisons are explicit data; the latter must agree with restriction of
cochains. The proof `h` is used only for propositions, never to select mathematical data.
The Hom complex and the derived Ext groups here use the same morphism universe. -/
@[stacks 0G1X, stacks 0G1Z]
noncomputable def of
    {B : Type u} [Category.{v} B] [Abelian B] [HasDerivedCategory.{v} B]
    {M : FilteredComplex B} {K : DerivedCategory B}
    (I : CochainComplex B ℤ) [I.IsKInjective] (e : DerivedCategory.Q.obj I ≅ K)
    {E : CohomologicalSpectralSequence AddCommGrpCat.{v} 0}
    (a : FilteredComplex.Association (HomModel.filtered M I) E)
    (c : HomModel.Comparison M I) (hc : c.IsCompatible)
    (h : IsSpectralSequence M K (HomModel.filtered M I) E)
    (hbounded : E.IsBounded)
    (hfinite : FilteredComplex.Cohomology.Filtration.IsFinite (HomModel.filtered M I))
    (hvanish : VanishesBelow M K)
    (hstabilize : StabilizesAbove M K) :
    Realization M K where
  original :=
    { filtered := HomModel.filtered M I
      sequence := E
      association := a
      bounded := hbounded
      finite := hfinite
      converges := h.converges hvanish hstabilize }
  isSpectralSequence := h
  pageOneIso := fun p q => a.pageOneIso p q ≪≫
    HomologicalComplex.homologyMapIso (c.gradedIso p) (p + q) ≪≫
      HomModel.homologyExtIso I e (M.gradedPiece (-p)) (p + q)
  targetIso := fun n => HomologicalComplex.homologyMapIso (HomModel.underlyingIso M I) n ≪≫
    HomModel.homologyExtIso I e M.underlying n

section HomModelComputations

variable {B : Type u} [Category.{v} B] [Abelian B] [HasDerivedCategory.{v} B]
  {M : FilteredComplex B} {K : DerivedCategory B}
  (I : CochainComplex B ℤ) [I.IsKInjective] (e : DerivedCategory.Q.obj I ≅ K)
  {E : CohomologicalSpectralSequence AddCommGrpCat.{v} 0}
  (a : FilteredComplex.Association (HomModel.filtered M I) E)
  (c : HomModel.Comparison M I) (hc : c.IsCompatible) (h : IsSpectralSequence M K (HomModel.filtered M I) E)
  (hb : E.IsBounded)
  (hf : FilteredComplex.Cohomology.Filtration.IsFinite (HomModel.filtered M I))
  (hv : VanishesBelow M K) (hs : StabilizesAbove M K)

/-- The constructor retains the supplied association, including its initial-page comparison. -/
@[simp]
theorem of_association : (of I e a c hc h hb hf hv hs).association = a := rfl

/-- Computation of the first-page comparison through the actual graded Hom complex. -/
theorem of_pageOneIso (p q : ℤ) :
    (of I e a c hc h hb hf hv hs).pageOneIso p q =
      a.pageOneIso p q ≪≫ HomologicalComplex.homologyMapIso (c.gradedIso p) (p + q) ≪≫
        HomModel.homologyExtIso I e (M.gradedPiece (-p)) (p + q) := rfl

/-- Computation of the abutment comparison through the actual Hom complex. -/
theorem of_targetIso (n : ℤ) :
    (of I e a c hc h hb hf hv hs).targetIso n =
      HomologicalComplex.homologyMapIso (HomModel.underlyingIso M I) n ≪≫
        HomModel.homologyExtIso I e M.underlying n := rfl

end HomModelComputations

/-! ## Maps -/

/-- A map of source-filtered Ext realizations.

For `f : M ⟶ N`, source Ext is contravariant, so the generic realization map runs from the
realization of `N` to that of `M`.  The two additional fields are precisely the first-page and
abutment naturality squares for this variance-correct direction. -/
@[stacks 0G1X, stacks 0G1Z]
structure Map {M N : FilteredComplex A} (f : M ⟶ N)
    {K : DerivedCategory A} (S : Realization M K) (T : Realization N K) where
  /-- The underlying representation-independent realization map, with source variance reversed. -/
  original : FilteredComplex.SpectralSequence.Realization.Map T.original S.original
  /-- Naturality of the selected first-page source-Ext comparisons. -/
  pageOne_hom : ∀ p q : ℤ,
    (original.sequenceMap.hom 1).f (p, q) ≫ (S.pageOneIso p q).hom =
      (T.pageOneIso p q).hom ≫
        (Source.gradedFunctor K (-p) (p + q)).map f.op
  /-- Naturality of the selected source-Ext abutment comparisons. -/
  target_hom : ∀ n : ℤ,
    HomologicalComplex.homologyMap
        (FilteredComplex.underlyingMap original.filteredMap) n ≫
        (S.targetIso n).hom =
      (T.targetIso n).hom ≫ (Source.filteredFunctor K n).map f.op

/-- The filtered-model component of a source Ext realization map. -/
@[stacks 0G1X, stacks 0G1Z]
noncomputable abbrev Map.filteredMap {M N : FilteredComplex A} {f : M ⟶ N}
    {K : DerivedCategory A} {S : Realization M K} {T : Realization N K}
    (m : Map f S T) : T.filtered ⟶ S.filtered :=
  m.original.filteredMap

/-- The spectral-sequence component of a source Ext realization map. -/
@[stacks 0G1X, stacks 0G1Z]
noncomputable abbrev Map.sequenceMap {M N : FilteredComplex A} {f : M ⟶ N}
    {K : DerivedCategory A} {S : Realization M K} {T : Realization N K}
    (m : Map f S T) : T.sequence ⟶ S.sequence :=
  m.original.sequenceMap

/-- The association morphism owned by the generic realization map. -/
@[stacks 0G1X, stacks 0G1Z]
noncomputable abbrev Map.toAssociationHom
    {M N : FilteredComplex A} {f : M ⟶ N}
    {K : DerivedCategory A} {S : Realization M K} {T : Realization N K}
    (m : Map f S T) :
    FilteredComplex.Association.Hom T.association S.association m.filteredMap :=
  m.original.toAssociationHom

/-- The association morphism of a source Ext map has the same (variance-reversed)
spectral-sequence component as the specialized map. -/
@[simp, stacks 0G1X, stacks 0G1Z]
theorem Map.toAssociationHom_hom
    {M N : FilteredComplex A} {f : M ⟶ N}
    {K : DerivedCategory A} {S : Realization M K} {T : Realization N K}
    (m : Map f S T) :
    m.toAssociationHom.hom = m.sequenceMap := rfl

/-- The first-page source naturality square exposed as a theorem. -/
@[reassoc, stacks 0G1X, stacks 0G1Z]
theorem Map.pageOne_naturality {M N : FilteredComplex A} {f : M ⟶ N}
    {K : DerivedCategory A} {S : Realization M K} {T : Realization N K}
    (m : Map f S T) (p q : ℤ) :
    (m.sequenceMap.hom 1).f (p, q) ≫ (S.pageOneIso p q).hom =
      (T.pageOneIso p q).hom ≫
        (Source.gradedFunctor K (-p) (p + q)).map f.op :=
  m.pageOne_hom p q

/-- The source abutment naturality square exposed as a theorem. -/
@[reassoc, stacks 0G1X, stacks 0G1Z]
theorem Map.target_naturality {M N : FilteredComplex A} {f : M ⟶ N}
    {K : DerivedCategory A} {S : Realization M K} {T : Realization N K}
    (m : Map f S T) (n : ℤ) :
    HomologicalComplex.homologyMap
        (FilteredComplex.underlyingMap m.filteredMap) n ≫
        (S.targetIso n).hom =
      (T.targetIso n).hom ≫ (Source.filteredFunctor K n).map f.op :=
  m.target_hom n

/-- The inverse first-page source-Ext comparisons are natural for a realization map. -/
@[reassoc, stacks 0G1X, stacks 0G1Z]
theorem Map.pageOne_inv_naturality {M N : FilteredComplex A} {f : M ⟶ N}
    {K : DerivedCategory A} {S : Realization M K} {T : Realization N K}
    (m : Map f S T) (p q : ℤ) :
    (Source.gradedFunctor K (-p) (p + q)).map f.op ≫ (S.pageOneIso p q).inv =
      (T.pageOneIso p q).inv ≫ (m.sequenceMap.hom 1).f (p, q) := sorry

/-- The inverse source-Ext abutment comparisons are natural for a realization map. -/
@[reassoc, stacks 0G1X, stacks 0G1Z]
theorem Map.target_inv_naturality {M N : FilteredComplex A} {f : M ⟶ N}
    {K : DerivedCategory A} {S : Realization M K} {T : Realization N K}
    (m : Map f S T) (n : ℤ) :
    (Source.filteredFunctor K n).map f.op ≫ (S.targetIso n).inv =
      (T.targetIso n).inv ≫
        HomologicalComplex.homologyMap
          (FilteredComplex.underlyingMap m.filteredMap) n := sorry

/- The inverse form is the computation form normally needed for the contravariant source model. -/
/-- The first-page source-Ext comparison can be inverted to recover the underlying page map. -/
@[reassoc, stacks 0G1X, stacks 0G1Z]
theorem Map.pageOne_naturality_inv {M N : FilteredComplex A} {f : M ⟶ N}
    {K : DerivedCategory A} {S : Realization M K} {T : Realization N K}
    (m : Map f S T) (p q : ℤ) :
    (T.pageOneIso p q).hom ≫
        (Source.gradedFunctor K (-p) (p + q)).map f.op ≫ (S.pageOneIso p q).inv =
      (m.sequenceMap.hom 1).f (p, q) := sorry

/-- The source-Ext abutment comparison can be inverted to recover the underlying homology map. -/
@[reassoc, stacks 0G1X, stacks 0G1Z]
theorem Map.target_naturality_inv {M N : FilteredComplex A} {f : M ⟶ N}
    {K : DerivedCategory A} {S : Realization M K} {T : Realization N K}
    (m : Map f S T) (n : ℤ) :
    (T.targetIso n).hom ≫ (Source.filteredFunctor K n).map f.op ≫ (S.targetIso n).inv =
      HomologicalComplex.homologyMap
        (FilteredComplex.underlyingMap m.filteredMap) n := sorry

/-- The identity map of a source-filtered Ext realization. -/
@[stacks 0G1X, stacks 0G1Z]
noncomputable def Map.id {M : FilteredComplex A} {K : DerivedCategory A}
    (S : Realization M K) : Map (𝟙 M) S S where
  original := FilteredComplex.SpectralSequence.Realization.Map.id S.original
  pageOne_hom := by sorry
  target_hom := by sorry

/-- The identity source Ext realization map has identity filtered component. -/
@[simp, stacks 0G1X, stacks 0G1Z]
theorem Map.id_filteredMap {M : FilteredComplex A} {K : DerivedCategory A}
    (S : Realization M K) :
    (Map.id S).filteredMap = 𝟙 S.filtered := rfl

/-- The identity source Ext realization map has identity spectral-sequence component. -/
@[simp, stacks 0G1X, stacks 0G1Z]
theorem Map.id_sequenceMap {M : FilteredComplex A} {K : DerivedCategory A}
    (S : Realization M K) :
    (Map.id S).sequenceMap = 𝟙 S.sequence := rfl

/-- The association morphism of the identity source Ext realization map is the canonical
association identity. -/
@[simp, stacks 0G1X, stacks 0G1Z]
theorem Map.toAssociationHom_id {M : FilteredComplex A} {K : DerivedCategory A}
    (S : Realization M K) :
    (Map.id S).toAssociationHom =
      FilteredComplex.Association.Hom.id S.association := sorry

/-- Compose source-filtered Ext maps.  The generic maps compose in the reverse order dictated by
source variance. -/
@[stacks 0G1X, stacks 0G1Z]
noncomputable def Map.comp
    {M N P : FilteredComplex A} {f : M ⟶ N} {g : N ⟶ P}
    {K : DerivedCategory A} {S : Realization M K} {T : Realization N K}
    {U : Realization P K} (m : Map f S T) (n : Map g T U) :
    Map (f ≫ g) S U where
  original := FilteredComplex.SpectralSequence.Realization.Map.comp n.original m.original
  pageOne_hom := by sorry
  target_hom := by sorry

/-- The filtered-model component of a composite source Ext map. -/
@[simp, stacks 0G1X, stacks 0G1Z]
theorem Map.comp_filteredMap
    {M N P : FilteredComplex A} {f : M ⟶ N} {g : N ⟶ P}
    {K : DerivedCategory A} {S : Realization M K} {T : Realization N K}
    {U : Realization P K} (m : Map f S T) (n : Map g T U) :
    (Map.comp m n).filteredMap = n.filteredMap ≫ m.filteredMap := rfl

/-- The spectral-sequence component of a composite source Ext map. -/
@[simp, stacks 0G1X, stacks 0G1Z]
theorem Map.comp_sequenceMap
    {M N P : FilteredComplex A} {f : M ⟶ N} {g : N ⟶ P}
    {K : DerivedCategory A} {S : Realization M K} {T : Realization N K}
    {U : Realization P K} (m : Map f S T) (n : Map g T U) :
    (Map.comp m n).sequenceMap = n.sequenceMap ≫ m.sequenceMap := rfl

/-- The association morphism of a composite source Ext realization map composes in the reverse
order forced by contravariance in the source variable. -/
@[simp, stacks 0G1X, stacks 0G1Z]
theorem Map.toAssociationHom_comp
    {M N P : FilteredComplex A} {f : M ⟶ N} {g : N ⟶ P}
    {K : DerivedCategory A} {S : Realization M K} {T : Realization N K}
    {U : Realization P K} (m : Map f S T) (n : Map g T U) :
    (Map.comp m n).toAssociationHom =
      FilteredComplex.Association.Hom.comp n.toAssociationHom m.toAssociationHom := sorry

/-- Extensionality for source Ext realization maps; the naturality fields are propositions. -/
@[ext, stacks 0G1X, stacks 0G1Z]
theorem Map.ext
    {M N : FilteredComplex A} {f : M ⟶ N}
    {K : DerivedCategory A} {S : Realization M K} {T : Realization N K}
    {m n : Map f S T} (h : m.original = n.original) : m = n := by
  cases m
  cases n
  cases h
  rfl

section HomModelMaps

set_option backward.isDefEq.respectTransparency false

variable {B : Type u} [Category.{v} B] [Abelian B] [HasDerivedCategory.{v} B]
  {M N : FilteredComplex B} {K : DerivedCategory B} (f : M ⟶ N)
  (I : CochainComplex B ℤ) [I.IsKInjective] (e : DerivedCategory.Q.obj I ≅ K)
  {EM EN : CohomologicalSpectralSequence AddCommGrpCat.{v} 0}
  (aM : FilteredComplex.Association (HomModel.filtered M I) EM)
  (aN : FilteredComplex.Association (HomModel.filtered N I) EN)
  (cM : HomModel.Comparison M I) (cN : HomModel.Comparison N I)
  (hcM : cM.IsCompatible) (hcN : cN.IsCompatible)
  (hM : IsSpectralSequence M K (HomModel.filtered M I) EM)
  (hN : IsSpectralSequence N K (HomModel.filtered N I) EN)
  (hbM : EM.IsBounded) (hbN : EN.IsBounded)
  (hfM : FilteredComplex.Cohomology.Filtration.IsFinite (HomModel.filtered M I))
  (hfN : FilteredComplex.Cohomology.Filtration.IsFinite (HomModel.filtered N I))
  (hvM : VanishesBelow M K) (hvN : VanishesBelow N K)
  (hsM : StabilizesAbove M K) (hsN : StabilizesAbove N K)
  (m : FilteredComplex.SpectralSequence.Realization.Map
    (of I e aN cN hcN hN hbN hfN hvN hsN).original
    (of I e aM cM hcM hM hbM hfM hvM hsM).original)

/-- Naturality for `of` follows from association naturality and restriction of Hom cochains. -/
@[reassoc]
theorem of_pageOne_naturality
    (hm : FilteredComplex.underlyingMap m.filteredMap ≫ (HomModel.underlyingIso M I).hom =
      (HomModel.underlyingIso N I).hom ≫
        CategoryTheory.CochainComplex.homComplexPrecomp (I := I) (FilteredComplex.underlyingMap f))
    (p q : ℤ) :
    (m.sequenceMap.hom 1).f (p, q) ≫
        ((of I e aM cM hcM hM hbM hfM hvM hsM).pageOneIso p q).hom =
      ((of I e aN cN hcN hN hbN hfN hvN hsN).pageOneIso p q).hom ≫
        (Source.gradedFunctor K (-p) (p + q)).map f.op := by
  have hpage := FilteredComplex.SpectralSequence.Realization.Map.pageOne_naturality m p q
  change (m.sequenceMap.hom 1).f (p, q) ≫ (aM.pageOneIso p q).hom =
    (aN.pageOneIso p q).hom ≫
      HomologicalComplex.homologyMap (FilteredComplex.gradedPieceMap m.filteredMap p) (p + q)
    at hpage
  have hgraded := HomModel.Comparison.naturality cM cN hcM hcN f m.filteredMap hm p
  change (m.sequenceMap.hom 1).f (p, q) ≫
      (aM.pageOneIso p q).hom ≫
        HomologicalComplex.homologyMap (cM.gradedIso p).hom (p + q) ≫
          (HomModel.homologyExtIso I e (M.gradedPiece (-p)) (p + q)).hom =
    (aN.pageOneIso p q).hom ≫
      HomologicalComplex.homologyMap (cN.gradedIso p).hom (p + q) ≫
        (HomModel.homologyExtIso I e (N.gradedPiece (-p)) (p + q)).hom ≫
          (Source.gradedFunctor K (-p) (p + q)).map f.op
  have hgradedH :
      HomologicalComplex.homologyMap (FilteredComplex.gradedPieceMap m.filteredMap p) (p + q) ≫
          HomologicalComplex.homologyMap (cM.gradedIso p).hom (p + q) =
        HomologicalComplex.homologyMap (cN.gradedIso p).hom (p + q) ≫
          HomologicalComplex.homologyMap (CategoryTheory.CochainComplex.homComplexPrecomp
            (I := I) (FilteredComplex.gradedPieceMap f (-p))) (p + q) := by
    simpa only [HomologicalComplex.homologyMap_comp] using
      congrArg (fun k => HomologicalComplex.homologyMap k (p + q)) hgraded
  calc
    _ = (aN.pageOneIso p q).hom ≫
        HomologicalComplex.homologyMap (FilteredComplex.gradedPieceMap m.filteredMap p) (p + q) ≫
        HomologicalComplex.homologyMap (cM.gradedIso p).hom (p + q) ≫
        (HomModel.homologyExtIso I e (M.gradedPiece (-p)) (p + q)).hom := by
      simpa only [Category.assoc] using congrArg (fun k => k ≫
        HomologicalComplex.homologyMap (cM.gradedIso p).hom (p + q) ≫
        (HomModel.homologyExtIso I e (M.gradedPiece (-p)) (p + q)).hom) hpage
    _ = (aN.pageOneIso p q).hom ≫
        HomologicalComplex.homologyMap (cN.gradedIso p).hom (p + q) ≫
        HomologicalComplex.homologyMap (CategoryTheory.CochainComplex.homComplexPrecomp
          (I := I) (FilteredComplex.gradedPieceMap f (-p))) (p + q) ≫
        (HomModel.homologyExtIso I e (M.gradedPiece (-p)) (p + q)).hom := by
      simpa only [Category.assoc] using congrArg (fun k => (aN.pageOneIso p q).hom ≫ k ≫
        (HomModel.homologyExtIso I e (M.gradedPiece (-p)) (p + q)).hom) hgradedH
    _ = _ := by
      rw [HomModel.homologyExtIso_naturality]
      rfl

/-- Naturality of the abutment comparison is induced by Hom precomposition. -/
@[reassoc]
theorem of_target_naturality
    (hm : FilteredComplex.underlyingMap m.filteredMap ≫ (HomModel.underlyingIso M I).hom =
      (HomModel.underlyingIso N I).hom ≫
        CategoryTheory.CochainComplex.homComplexPrecomp (I := I) (FilteredComplex.underlyingMap f))
    (n : ℤ) :
    HomologicalComplex.homologyMap (FilteredComplex.underlyingMap m.filteredMap) n ≫
        ((of I e aM cM hcM hM hbM hfM hvM hsM).targetIso n).hom =
      ((of I e aN cN hcN hN hbN hfN hvN hsN).targetIso n).hom ≫
        (Source.filteredFunctor K n).map f.op := by
  have hm' : FilteredComplex.underlyingMap m.filteredMap =
      CategoryTheory.CochainComplex.homComplexPrecomp (I := I) (FilteredComplex.underlyingMap f) := by
    change FilteredComplex.underlyingMap m.filteredMap ≫
        𝟙 (of I e aM cM hcM hM hbM hfM hvM hsM).original.filtered.underlying =
      𝟙 (of I e aN cN hcN hN hbN hfN hvN hsN).original.filtered.underlying ≫
        CategoryTheory.CochainComplex.homComplexPrecomp (I := I)
          (FilteredComplex.underlyingMap f) at hm
    simpa only [Category.comp_id, Category.id_comp] using hm
  change HomologicalComplex.homologyMap (FilteredComplex.underlyingMap m.filteredMap) n ≫
      HomologicalComplex.homologyMap (𝟙 _) n ≫
        (HomModel.homologyExtIso I e M.underlying n).hom =
    HomologicalComplex.homologyMap (𝟙 _) n ≫
      (HomModel.homologyExtIso I e N.underlying n).hom ≫
        (Source.filteredFunctor K n).map f.op
  simp only [HomologicalComplex.homologyMap_id, Category.id_comp]
  rw [hm']
  exact HomModel.homologyExtIso_naturality I e (FilteredComplex.underlyingMap f) n

/-- Package an association-induced Hom map. The Ext naturality squares are consequences
of the Hom comparison data, rather than additional input fields. -/
def Map.ofHomModel
    (hm : FilteredComplex.underlyingMap m.filteredMap ≫ (HomModel.underlyingIso M I).hom =
      (HomModel.underlyingIso N I).hom ≫
        CategoryTheory.CochainComplex.homComplexPrecomp (I := I) (FilteredComplex.underlyingMap f)) : Map f
    (of I e aM cM hcM hM hbM hfM hvM hsM) (of I e aN cN hcN hN hbN hfN hvN hsN) where
  original := m
  pageOne_hom := of_pageOne_naturality f I e aM aN cM cN hcM hcN hM hN hbM hbN
    hfM hfN hvM hvN hsM hsN m hm
  target_hom := of_target_naturality f I e aM aN cM cN hcM hcN hM hN hbM hbN
    hfM hfN hvM hvN hsM hsN m hm

end HomModelMaps

/-- Every filtered source map admits compatible associated Ext spectral sequences, with
contravariant first-page and underlying-cohomology comparisons.

The witnesses use association data rather than `Realization`, which also requires boundedness,
a finite cohomology filtration, and convergence. As in Stacks 0G1Z, the spectral sequences here
are bounded from page one and converge only under `VanishesBelow` and `StabilizesAbove`, via
the two `IsSpectralSequence` predicates. No boundedness of the zeroth page is asserted. -/
@[stacks 0G1Z]
theorem existsMap [IsGrothendieckAbelian.{w} A]
    {M N : FilteredComplex A} {K : DerivedCategory A} (f : M ⟶ N) :
    ∃ (FM FN : FilteredComplex AddCommGrpCat.{t})
      (EM EN : CohomologicalSpectralSequence AddCommGrpCat.{t} 0),
      IsSpectralSequence M K FM EM ∧ IsSpectralSequence N K FN EN ∧
      ∃ (aM : FilteredComplex.Association FM EM)
        (aN : FilteredComplex.Association FN EN) (g : FN ⟶ FM)
        (m : FilteredComplex.Association.Hom aN aM g)
        (eM : ∀ p q : ℤ, (EM.page 1).X (p, q) ≅
          addCommGrp (DerivedCategory.Q.obj (M.gradedPiece (-p))) K (p + q))
        (eN : ∀ p q : ℤ, (EN.page 1).X (p, q) ≅
          addCommGrp (DerivedCategory.Q.obj (N.gradedPiece (-p))) K (p + q))
        (tM : ∀ n : ℤ, FM.underlying.homology n ≅
          addCommGrp (DerivedCategory.Q.obj M.underlying) K n)
        (tN : ∀ n : ℤ, FN.underlying.homology n ≅
          addCommGrp (DerivedCategory.Q.obj N.underlying) K n),
        (∀ p q : ℤ, (m.hom.hom 1).f (p, q) ≫ (eM p q).hom =
          (eN p q).hom ≫ (Source.gradedFunctor K (-p) (p + q)).map f.op) ∧
        (∀ n : ℤ, HomologicalComplex.homologyMap (FilteredComplex.underlyingMap g) n ≫
          (tM n).hom = (tN n).hom ≫ (Source.filteredFunctor K n).map f.op) := sorry

end Realization

end Derived

end CategoryTheory.DerivedCategory.Ext.Source
