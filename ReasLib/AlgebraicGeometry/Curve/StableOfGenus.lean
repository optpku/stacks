module

public import ReasLib.AlgebraicGeometry.Scheme.Variety.Curve.Stable
public import ReasLib.Algebra.Category.ModuleCat.Sheaf.FiniteLocallyFree.Rank
public import ReasLib.Algebra.Category.ModuleCat.Sheaf.Rank
public import ReasLib.AlgebraicGeometry.RingedSpace.Module.HigherDirectImage
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Curve.Stable
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Curve.Genus
public import ReasLib.AlgebraicGeometry.Curve.StableCurves
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Module.SchemeComparison.HigherDirectImage

/-!
# Stable families of a given genus

This file records the unbundled property of being a stable family of curves of
genus `g` and uniqueness of that genus. It also records the comparison with the
canonical genus loci of the stack of curves, their clopen decomposition over
arbitrary bases, and the two standard geometric characterizations over a field.
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry CategoryTheory.Limits
open AlgebraicGeometry.RingedSpace.Hom
open AlgebraicGeometry.Scheme
open AlgebraicGeometry.SchemeOverField
open Scheme.DerivedQCoh.ProperDualizingComplex
open SheafOfModules
open TopologicalSpace
open scoped AlgebraicGeometry

noncomputable section

universe u

namespace AlgebraicGeometry

/-- A stable family of genus `g` is proper and stable, with first higher direct
image of the structure sheaf finite locally free of rank `g`. Properness is
included here because the generalized scheme predicate `IsStableFamily` does
not include it. Together these conditions give the curve family of tag 0E78. -/
def IsStableFamilyOfGenus {X S : Scheme.{u}} (g : ℕ) (f : X ⟶ S) : Prop :=
  (IsProper f ∧ IsStableFamily f) ∧
    IsFiniteLocallyFreeOfRank g
      (higherDirectImageModule f.toShHom (unit X.ringCatSheaf) 1)

/-- A stable family of genus `g` is a proper stable morphism whose first higher
direct image of the structure sheaf is finite locally free of rank `g`. -/
theorem isStableFamilyOfGenus_iff {X S : Scheme.{u}} (g : ℕ) (f : X ⟶ S) :
    IsStableFamilyOfGenus g f ↔
      (IsProper f ∧ IsStableFamily f) ∧
        IsFiniteLocallyFreeOfRank g
          (higherDirectImageModule f.toShHom (unit X.ringCatSheaf) 1) :=
  Iff.rfl

/-- Over an empty base the fixed-rank condition is vacuous: a proper stable
family belongs to every genus piece. This is why genus uniqueness requires a
nonempty base, while the genus loci themselves allow empty bases. -/
theorem isStableFamilyOfGenus_iff_of_isEmpty {X S : Scheme.{u}} [IsEmpty S]
    (g : ℕ) (f : X ⟶ S) :
    IsStableFamilyOfGenus g f ↔ IsProper f ∧ IsStableFamily f := by
  refine ⟨fun h ↦ h.1, fun h ↦ ⟨h, ?_⟩⟩
  let M := higherDirectImageModule f.toShHom (unit X.ringCatSheaf) 1
  let q : M.LocalGeneratorsData := {
    I := PEmpty.{u + 1}
    X := fun i ↦ i.elim
    coversTop := by
      intro U x hx
      exact isEmptyElim x
    generators := fun i ↦ i.elim }
  letI : q.IsLocallyFreeData := ⟨fun i ↦ i.elim⟩
  letI : q.IsFiniteType := ⟨fun i ↦ i.elim⟩
  exact {
    toIsFiniteLocallyFree := ⟨q, inferInstance, inferInstance⟩
    exists_rank_data := ⟨q, { equivFin := fun i ↦ i.elim }⟩ }

/-- A proper scheme of dimension at most one over a field is a stable curve if
and only if it is a stable family of some genus `g ≥ 2`. -/
theorem exists_isStableFamilyOfGenus_iff {k : Type u} [Field k]
    (X : SchemeOverField k) [IsProper X.hom]
    (hdim : topologicalKrullDim X.left ≤ 1) :
    isStableCurve X ↔ ∃ g : ℕ, IsStableFamilyOfGenus (g + 2) X.hom :=
  sorry

/-- Over a nonempty base, the locally free rank of a stable family of a given genus is unique,
so the genus-`g` pieces are disjoint. The base must be nonempty: over the empty scheme every
module sheaf is finite locally free of every rank, so the family has every genus. -/
theorem eq_of_isStableFamilyOfGenus {X S : Scheme.{u}} [Nonempty S] {f : X ⟶ S} {g g' : ℕ}
    (hg : IsStableFamilyOfGenus g f) (hg' : IsStableFamilyOfGenus g' f) :
    g = g' := by
  let M := higherDirectImageModule f.toShHom (unit X.ringCatSheaf) 1
  letI : IsFiniteLocallyFreeOfRank g M := hg.2
  have h := IsFiniteLocallyFreeOfRank.rankAtStalk_eq g M
    (fun x ↦ inferInstanceAs (Nontrivial (S.presheaf.stalk x)))
  letI : IsFiniteLocallyFreeOfRank g' M := hg'.2
  have h' := IsFiniteLocallyFreeOfRank.rankAtStalk_eq g' M
    (fun x ↦ inferInstanceAs (Nontrivial (S.presheaf.stalk x)))
  obtain ⟨s⟩ := ‹Nonempty S›
  have heq : (g : ℕ∞) = (g' : ℕ∞) := (congrFun h s).symm.trans (congrFun h' s)
  exact_mod_cast heq

/-- A proper scheme of dimension at most one over a field is a stable family of
genus `g ≥ 2` if and only if it is at-worst-nodal of dimension one, has constant
global functions, has genus `g`, and has neither a rational tail nor a rational
bridge. -/
theorem isStableFamilyOfGenus_iff_atWorstNodal_genus
    {k : Type u} [Field k] (X : SchemeOverField k) [IsProper X.hom]
    (hdim : topologicalKrullDim X.left ≤ 1) (g : ℕ) (hg : 2 ≤ g) :
    IsStableFamilyOfGenus g X.hom ↔
      atWorstNodal X ∧
        ∃ (hdim1 : topologicalKrullDim X.left = 1)
          (hΓ : Function.Bijective (Scheme.Hom.globalSectionsMap X.hom)),
          genus X hdim1 hΓ = g ∧
            ¬ Nonempty (RationalTail X) ∧ ¬ Nonempty (RationalBridge X) :=
  sorry

/-- A proper scheme of dimension at most one over a field is a stable family of
genus `g ≥ 2` if and only if it is at-worst-nodal of dimension one, has constant
global functions, has genus `g`, and has ample canonical dualizing module. -/
theorem isStableFamilyOfGenus_iff_curveDualizingModule_isAmple
    {k : Type u} [Field k] (X : SchemeOverField k) [IsProper X.hom]
    (hdim : topologicalKrullDim X.left ≤ 1) (g : ℕ) (hg : 2 ≤ g) :
    IsStableFamilyOfGenus g X.hom ↔
      atWorstNodal X ∧
        ∃ (hdim1 : topologicalKrullDim X.left = 1)
          (hΓ : Function.Bijective (Scheme.Hom.globalSectionsMap X.hom)),
          genus X hdim1 hΓ = g ∧
            Scheme.Modules.isAmpleObject (curveDualizingModule X.hom) :=
  sorry

end AlgebraicGeometry

namespace AlgebraicGeometry.AlgebraicSpace.Spaces.Curves

/-- A proper stable scheme morphism, as an object of the canonical category
of curve families. The total space and structure map are the represented
scheme and its given map; no family is selected from an existence theorem. -/
def mkOfStableScheme {X S : Scheme.{u}} (f : X ⟶ S)
    [IsProper f] [AlgebraicGeometry.IsStableFamily f] : Obj S :=
  let h : Over.mk f ⟶ Over.mk (𝟙 S) := Over.homMk f (Category.comp_id f)
  letI : IsProper h.left := ‹IsProper f›
  letI : AlgebraicGeometry.IsStableFamily h.left := ‹AlgebraicGeometry.IsStableFamily f›
  letI : AlgebraicSpace.IsStableFamily (ofOverMap h) := instIsStableFamily_ofOverMap h
  mk (ofOverMap h)

/-- The canonical family retains the given scheme morphism. -/
theorem mkOfStableScheme_hom {X S : Scheme.{u}} (f : X ⟶ S)
    [IsProper f] [AlgebraicGeometry.IsStableFamily f] :
    hom (mkOfStableScheme f) =
      ofOverMap (Over.homMk f (Category.comp_id f) :
        Over.mk f ⟶ Over.mk (𝟙 S)) := rfl

/-- A proper stable scheme family of genus `g` defines a point of the same
genus-`g` stable moduli locus. The rank is transported from its Zariski `R¹`,
not assumed separately on the algebraic-space model. -/
theorem stableOfGenus_mkOfStableScheme {X S : Scheme.{u}} (g : ℕ) (f : X ⟶ S)
    [IsProper f] [AlgebraicGeometry.IsStableFamily f]
    (hg : IsStableFamilyOfGenus g f) : stableOfGenus g S (mkOfStableScheme f) := by
  let h : Over.mk f ⟶ Over.mk (𝟙 S) := Over.homMk f (Category.comp_id f)
  letI : IsProper h.left := ‹IsProper f›
  letI : AlgebraicGeometry.IsStableFamily h.left := ‹AlgebraicGeometry.IsStableFamily f›
  refine ⟨(stable_iff (mkOfStableScheme f)).mpr (instIsStableFamily_ofOverMap h), ?_⟩
  exact (Modules.higherDirectImageOne_ofOverMap_rank_iff h g).mpr hg.2

/-- The fixed-genus stable locus is the intersection of the stable locus with
the canonical genus locus. This compares the ordinary ringed-site `R¹` used
by `stableOfGenus` with the derived model used by `ofGenus`. -/
theorem stableOfGenus_eq_inf_ofGenus (g : ℕ) (S : Scheme.{u}) :
    stableOfGenus g S = stable S ⊓ ofGenus g S :=
  sorry

/-- A classifying family factors through the stable genus-`g` locus precisely
when it is stable and its ordinary ringed-site `R¹ f_* 𝒪` has rank `g`.
The family object already includes the proper, flat, finitely presented
curve-family conditions; no field or nonemptiness assumption is needed. -/
theorem stableOfGenus_iff_isStableFamily (g : ℕ) {S : Scheme.{u}} (P : Obj S) :
    stableOfGenus g S P ↔
      AlgebraicSpace.IsStableFamily (hom P) ∧
        IsFiniteLocallyFreeOfRank g
          (AlgebraicSpace.higherDirectImageOne (hom P)) := by
  rw [stableOfGenus_iff, stable_iff]

/-- The stack of stable curves is the disjoint union of its clopen genus
pieces indexed by `n + 2`. On every stable family these pieces are represented
by a disjoint clopen cover of the base, universally for cartesian morphisms
of families. Empty bases are allowed. -/
theorem exists_stableOfGenus_clopen_decomposition {S : Scheme.{u}} (P : Obj S)
    (h : stable S P) :
    ∃ U : ℕ → (base P).left.Opens,
      iSup U = ⊤ ∧
        Pairwise (fun n n' ↦ Disjoint (U n : Set (base P).left) (U n')) ∧
          (∀ n, IsClopen (U n : Set (base P).left)) ∧
            ∀ n, ∀ {Q : Obj S} (φ : Q ⟶ P),
              stableOfGenus (n + 2) S Q ↔ Set.range (baseMap φ).left ⊆ U n :=
  sorry

/-- For a proper scheme of dimension at most one over a field, the canonical
classifying family belongs to the stable genus locus exactly when the scheme
structure morphism is a stable family of that genus. -/
theorem classifying_factorsThrough_stableOfGenus_iff
    {k : Type u} [Field k] (X : SchemeOverField k) [IsProper X.hom]
    (hdim : topologicalKrullDim X.left ≤ 1) (g : ℕ) :
    stableOfGenus g (Spec (CommRingCat.of k)) (mkOfSchemeOverField X hdim) ↔
      IsStableFamilyOfGenus g X.hom :=
  sorry

/-- The field-valued points of the canonical stable genus-`g` substack are
exactly the nodal genus-`g` curves with constant global functions and without
rational tails or bridges. -/
theorem classifying_factorsThrough_stableOfGenus_iff_scheme
    {k : Type u} [Field k] (X : SchemeOverField k) [IsProper X.hom]
    (hdim : topologicalKrullDim X.left ≤ 1) (g : ℕ) (hg : 2 ≤ g) :
    stableOfGenus g (Spec (CommRingCat.of k)) (mkOfSchemeOverField X hdim) ↔
      atWorstNodal X ∧
        ∃ (hdim1 : topologicalKrullDim X.left = 1)
          (hΓ : Function.Bijective (Scheme.Hom.globalSectionsMap X.hom)),
          genus X hdim1 hΓ = g ∧
            ¬ Nonempty (RationalTail X) ∧ ¬ Nonempty (RationalBridge X) := by
  rw [classifying_factorsThrough_stableOfGenus_iff,
    isStableFamilyOfGenus_iff_atWorstNodal_genus X hdim g hg]

/-- Equivalently, field-valued points are nodal genus-`g` curves with constant
global functions and ample canonical dualizing module. -/
theorem classifying_factorsThrough_stableOfGenus_iff_scheme_dualizing
    {k : Type u} [Field k] (X : SchemeOverField k) [IsProper X.hom]
    (hdim : topologicalKrullDim X.left ≤ 1) (g : ℕ) (hg : 2 ≤ g) :
    stableOfGenus g (Spec (CommRingCat.of k)) (mkOfSchemeOverField X hdim) ↔
      atWorstNodal X ∧
        ∃ (hdim1 : topologicalKrullDim X.left = 1)
          (hΓ : Function.Bijective (Scheme.Hom.globalSectionsMap X.hom)),
          genus X hdim1 hΓ = g ∧
            Scheme.Modules.isAmpleObject (curveDualizingModule X.hom) := by
  rw [classifying_factorsThrough_stableOfGenus_iff,
    isStableFamilyOfGenus_iff_curveDualizingModule_isAmple X hdim g hg]

end AlgebraicGeometry.AlgebraicSpace.Spaces.Curves
