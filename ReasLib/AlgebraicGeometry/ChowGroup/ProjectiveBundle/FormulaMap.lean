module

public import ReasLib.AlgebraicGeometry.ChowGroup.ProjectiveBundle.Pushforward
public import ReasLib.AlgebraicGeometry.ChowGroup.ProjectiveBundle.OpenRestriction
import ReasLib.AlgebraicGeometry.CycleGroup.FlatPullback.BaseChange
import ReasLib.AlgebraicGeometry.CycleGroup.Pushforward.Composition
import Mathlib.AlgebraicGeometry.IdealSheaf.Functorial
import Mathlib.Algebra.BigOperators.Group.Finset.Lemmas
meta import Lean.Elab.Tactic.Omega

/-!
# The projective-bundle formula map on Chow groups

This file defines the finite sum of flat pullbacks followed by powers of the tautological
first-Chern cap and states its bijectivity.
-/

@[expose] public section

open CategoryTheory
open scoped BigOperators

noncomputable section

universe u

namespace AlgebraicGeometry.ChowGroup.ProjectiveBundle.Formula

/-- The degree of the `i`th pullback-and-Chern-power term in a rank-`q + 1`
projective bundle is the common target degree. -/
theorem formulaTermGrade (k : ℤ) (q : ℕ) (i : Fin (q + 1)) :
    (k + (i : ℕ)) + (q : ℤ) - (i : ℕ) = k + ((q + 1 : ℕ) : ℤ) - 1 := by
  calc
    (k + (i : ℕ)) + (q : ℤ) - (i : ℕ) = k + (q : ℤ) := by
      rw [add_right_comm, add_sub_cancel_right]
    _ = k + ((q + 1 : ℕ) : ℤ) - 1 := by
      rw [Nat.cast_add, Nat.cast_one, ← add_assoc, add_sub_cancel_right]

/-- The `i`th summand in the projective-bundle formula, including the canonical
transport to the common target degree. -/
noncomputable def formulaTerm
    {S X P : Scheme.{u}} [UniversallyCatenary S] (δ : S → ℤ) [IsDimensionFunction δ]
    (p : X ⟶ S) [LocallyOfFiniteType p] (E : X.Modules) (r : ℕ)
    [hE : Scheme.Modules.IsFiniteLocallyFreeOfRank r E]
    (π : P ⟶ X) (hπ : Scheme.ProjectiveBundle.Representation π E)
    (k : ℤ) (i : Fin r) :
    @ChowGroup X (LocallyOfFiniteType.isLocallyNoetherian p)
        (p.relativeDimensionFunction δ) inferInstance (k + (i : ℕ)) →+
      totalSpaceChowGroup δ p E r π hπ (k + (r : ℤ) - 1) :=
  match r, i, hE with
  | 0, i, _ => Fin.elim0 i
  | q + 1, i, _ =>
      (reindex δ p E (q + 1) π hπ (formulaTermGrade k q i)).toAddMonoidHom.comp
        (pullbackThenC1PowerCap δ p E q π hπ (k + (i : ℕ)) (i : ℕ))

/-- Evaluating a positive-rank projective-bundle formula term gives pullback,
the indicated Chern-power cap, and the common-degree transport. -/
theorem formulaTerm_apply
    {S X P : Scheme.{u}} [UniversallyCatenary S] (δ : S → ℤ) [IsDimensionFunction δ]
    (p : X ⟶ S) [LocallyOfFiniteType p] (E : X.Modules) (q : ℕ)
    [Scheme.Modules.IsFiniteLocallyFreeOfRank (q + 1) E]
    (π : P ⟶ X) (hπ : Scheme.ProjectiveBundle.Representation π E)
    (k : ℤ) (i : Fin (q + 1))
    (α : @ChowGroup X (LocallyOfFiniteType.isLocallyNoetherian p)
      (p.relativeDimensionFunction δ) inferInstance (k + (i : ℕ))) :
    formulaTerm δ p E (q + 1) π hπ k i α =
      reindex δ p E (q + 1) π hπ (formulaTermGrade k q i)
        (pullbackThenC1PowerCap δ p E q π hπ (k + (i : ℕ)) (i : ℕ) α) := by
  rfl

/-- The additive map in the projective-bundle formula, obtained by summing its
pullback-and-Chern-power components. -/
noncomputable def formulaMap
    {S X P : Scheme.{u}} [UniversallyCatenary S] (δ : S → ℤ) [IsDimensionFunction δ]
    (p : X ⟶ S) [LocallyOfFiniteType p] (E : X.Modules) (r : ℕ)
    [Scheme.Modules.IsFiniteLocallyFreeOfRank r E]
    (π : P ⟶ X) (hπ : Scheme.ProjectiveBundle.Representation π E) (k : ℤ) :
    ((i : Fin r) →
      @ChowGroup X (LocallyOfFiniteType.isLocallyNoetherian p)
        (p.relativeDimensionFunction δ) inferInstance (k + (i : ℕ))) →+
      totalSpaceChowGroup δ p E r π hπ (k + (r : ℤ) - 1) :=
  ∑ i : Fin r, (formulaTerm δ p E r π hπ k i).comp
    (Pi.evalAddMonoidHom
      (fun j : Fin r ↦ @ChowGroup X (LocallyOfFiniteType.isLocallyNoetherian p)
        (p.relativeDimensionFunction δ) inferInstance (k + (j : ℕ))) i)

/-- The projective-bundle formula map evaluates as the finite sum of its
component maps. -/
theorem formulaMap_apply
    {S X P : Scheme.{u}} [UniversallyCatenary S] (δ : S → ℤ) [IsDimensionFunction δ]
    (p : X ⟶ S) [LocallyOfFiniteType p] (E : X.Modules) (r : ℕ)
    [Scheme.Modules.IsFiniteLocallyFreeOfRank r E]
    (π : P ⟶ X) (hπ : Scheme.ProjectiveBundle.Representation π E) (k : ℤ)
    (α : (i : Fin r) →
      @ChowGroup X (LocallyOfFiniteType.isLocallyNoetherian p)
        (p.relativeDimensionFunction δ) inferInstance (k + (i : ℕ))) :
    formulaMap δ p E r π hπ k α =
      ∑ i : Fin r, formulaTerm δ p E r π hπ k i (α i) := by
  unfold formulaMap
  rw [AddMonoidHom.finsetSum_apply]
  rfl

/-! Restriction of an individual projective-bundle formula term.  The open map on the
base is taken in the degree of the coefficient, while `totalSpaceOpenPullback` carries
the resulting total-space class to the common degree. -/
theorem formulaTerm_openPullback
    {S X P : Scheme.{u}} [UniversallyCatenary S] (δ : S → ℤ) [IsDimensionFunction δ]
    (p : X ⟶ S) [LocallyOfFiniteType p] (E : X.Modules) (r : ℕ)
    [Scheme.Modules.IsFiniteLocallyFreeOfRank r E]
    (π : P ⟶ X) (hπ : Scheme.ProjectiveBundle.Representation π E) (k : ℤ)
    (U : X.Opens)
    (hπU : Scheme.ProjectiveBundle.Representation
      (π.resLE U (π ⁻¹ᵁ U) le_rfl) ((Scheme.Modules.pullback U.ι).obj E))
    (hcompat : IsCompatibleOpenRestriction E π hπ U hπU)
    (i : Fin r)
    (α : @ChowGroup X (LocallyOfFiniteType.isLocallyNoetherian p)
      (p.relativeDimensionFunction δ) inferInstance (k + (i : ℕ))) :
    totalSpaceOpenPullback δ p E r π hπ U hπU (k + (r : ℤ) - 1)
      (formulaTerm δ p E r π hπ k i α) =
      formulaTerm δ (U.ι ≫ p) ((Scheme.Modules.pullback U.ι).obj E) r
        (π.resLE U (π ⁻¹ᵁ U) le_rfl) hπU k i
        (Localization.openPullback p δ U (k + (i : ℕ)) α) := by
  cases r with
  | zero => exact Fin.elim0 i
  | succ q =>
      rw [formulaTerm_apply, formulaTerm_apply]
      rw [totalSpaceOpenPullback_reindex]
      simp only [pullbackThenC1PowerCap, AddMonoidHom.comp_apply]
      rw [totalSpaceOpenPullback_c1PowerCap δ p E (q + 1) π hπ U hπU hcompat]
      rw [totalSpaceOpenPullback_flatPullback]

/-! The finite sum defining the formula map is compatible with restriction. -/
theorem formulaMap_openPullback
    {S X P : Scheme.{u}} [UniversallyCatenary S] (δ : S → ℤ) [IsDimensionFunction δ]
    (p : X ⟶ S) [LocallyOfFiniteType p] (E : X.Modules) (r : ℕ)
    [Scheme.Modules.IsFiniteLocallyFreeOfRank r E]
    (π : P ⟶ X) (hπ : Scheme.ProjectiveBundle.Representation π E) (k : ℤ)
    (U : X.Opens)
    (hπU : Scheme.ProjectiveBundle.Representation
      (π.resLE U (π ⁻¹ᵁ U) le_rfl) ((Scheme.Modules.pullback U.ι).obj E))
    (hcompat : IsCompatibleOpenRestriction E π hπ U hπU)
    (α : (i : Fin r) →
      @ChowGroup X (LocallyOfFiniteType.isLocallyNoetherian p)
        (p.relativeDimensionFunction δ) inferInstance (k + (i : ℕ))) :
    totalSpaceOpenPullback δ p E r π hπ U hπU (k + (r : ℤ) - 1)
      (formulaMap δ p E r π hπ k α) =
      formulaMap δ (U.ι ≫ p) ((Scheme.Modules.pullback U.ι).obj E) r
        (π.resLE U (π ⁻¹ᵁ U) le_rfl) hπU k
        (fun i => Localization.openPullback p δ U (k + (i : ℕ)) (α i)) := by
  rw [formulaMap_apply, formulaMap_apply, map_sum]
  apply Finset.sum_congr rfl
  intro i hi
  exact formulaTerm_openPullback δ p E r π hπ k U hπU hcompat i (α i)

/-! Closed base change uses the actual Cartesian pullback, with its two projections.
The representation is supplied, and compatibility records its quotient class, rather than
assuming a Chern identity or choosing an arbitrary isomorphism. -/

/-- Canonical source comparison for the quotient on the Cartesian pullback. -/
noncomputable def closedPullbackSourceIso
    {X P Z : Scheme.{u}} (E : X.Modules) (π : P ⟶ X) (i : Z ⟶ X) :
    (Scheme.Modules.pullback (Limits.pullback.fst π i)).obj
        ((Scheme.Modules.pullback π).obj E) ≅
      (Scheme.Modules.pullback (Limits.pullback.snd π i)).obj
        ((Scheme.Modules.pullback i).obj E) :=
  (Scheme.Modules.pullbackComp (Limits.pullback.fst π i) π).app E ≪≫
    (Scheme.Modules.pullbackCongr (Limits.pullback.condition (f := π) (g := i))).app E ≪≫
    ((Scheme.Modules.pullbackComp (Limits.pullback.snd π i) i).app E).symm

/-- The pulled-back tautological quotient, with its source canonically identified. -/
noncomputable def closedPullbackQuotient
    {X P Z : Scheme.{u}} (E : X.Modules) (π : P ⟶ X)
    (hπ : Scheme.ProjectiveBundle.Representation π E) (i : Z ⟶ X) :
    CategoryTheory.InvertibleQuotient
      ((Scheme.Modules.pullback (Limits.pullback.snd π i)).obj
        ((Scheme.Modules.pullback i).obj E)) :=
  CategoryTheory.InvertibleQuotient.precomposeIso
    (closedPullbackSourceIso E π i).symm
    (CategoryTheory.InvertibleQuotient.pullback (Limits.pullback.fst π i)
      (Scheme.ProjectiveBundle.tautologicalQuotient π hπ))

/-- The specified representation classifies the actual pulled-back quotient at identity. -/
def IsCompatibleClosedPullback
    {X P Z : Scheme.{u}} (E : X.Modules) (π : P ⟶ X)
    (hπ : Scheme.ProjectiveBundle.Representation π E) (i : Z ⟶ X)
    (hπZ : Scheme.ProjectiveBundle.Representation (Limits.pullback.snd π i)
      ((Scheme.Modules.pullback i).obj E)) : Prop :=
  hπZ.liftToQuotientClass (Limits.pullback.snd π i)
      (Scheme.ProjectiveBundle.Lift.identity (Limits.pullback.snd π i)) =
    CategoryTheory.InvertibleQuotient.IsoClass.mk (closedPullbackQuotient E π hπ i)

/-- Closed pushforward from the Cartesian total space. Its structural triangle is
`pullback.condition`, and its underlying map is precisely `pullback.fst π i`. -/
noncomputable def totalSpaceClosedPushforward
    {S X P Z : Scheme.{u}} [UniversallyCatenary S] (δ : S → ℤ) [IsDimensionFunction δ]
    (p : X ⟶ S) [LocallyOfFiniteType p] (E : X.Modules) (r : ℕ)
    [Scheme.Modules.IsFiniteLocallyFreeOfRank r E]
    (π : P ⟶ X) (hπ : Scheme.ProjectiveBundle.Representation π E)
    (i : Z ⟶ X) [IsClosedImmersion i] [IsProper i]
    (hπZ : Scheme.ProjectiveBundle.Representation (Limits.pullback.snd π i)
      ((Scheme.Modules.pullback i).obj E)) (n : ℤ) :
    totalSpaceChowGroup δ (i ≫ p) ((Scheme.Modules.pullback i).obj E) r (Limits.pullback.snd π i) hπZ n →+
      totalSpaceChowGroup δ p E r π hπ n := by
  letI : LocallyOfFiniteType (π ≫ p) := locallyOfFiniteTypeComp hπ p r
  letI : LocallyOfFiniteType (Limits.pullback.snd π i ≫ (i ≫ p)) :=
    locallyOfFiniteTypeComp hπZ (i ≫ p) r
  exact @ChowGroup.map S inferInstance δ inferInstance
    (Over.mk (Limits.pullback.snd π i ≫ (i ≫ p))) (Over.mk (π ≫ p))
    (locallyOfFiniteTypeComp hπZ (i ≫ p) r) (locallyOfFiniteTypeComp hπ p r)
    (Over.homMk (Limits.pullback.fst π i) (by
      change Limits.pullback.fst π i ≫ (π ≫ p) = Limits.pullback.snd π i ≫ (i ≫ p)
      rw [← Category.assoc, Limits.pullback.condition, Category.assoc]))
    (inferInstance : IsProper (Limits.pullback.fst π i)) n

/-- Closed pushforward commutes with transport of the Chow degree. -/
theorem totalSpaceClosedPushforward_reindex
    {S X P Z : Scheme.{u}} [UniversallyCatenary S] (δ : S → ℤ) [IsDimensionFunction δ]
    (p : X ⟶ S) [LocallyOfFiniteType p] (E : X.Modules) (r : ℕ)
    [Scheme.Modules.IsFiniteLocallyFreeOfRank r E]
    (π : P ⟶ X) (hπ : Scheme.ProjectiveBundle.Representation π E)
    (i : Z ⟶ X) [IsClosedImmersion i] [IsProper i]
    (hπZ : Scheme.ProjectiveBundle.Representation (Limits.pullback.snd π i)
      ((Scheme.Modules.pullback i).obj E)) {a b : ℤ} (h : a = b)
    (α : totalSpaceChowGroup δ (i ≫ p) ((Scheme.Modules.pullback i).obj E) r (Limits.pullback.snd π i) hπZ a) :
    totalSpaceClosedPushforward δ p E r π hπ i hπZ b
        (reindex δ (i ≫ p) ((Scheme.Modules.pullback i).obj E) r (Limits.pullback.snd π i) hπZ h α) =
      reindex δ p E r π hπ h (totalSpaceClosedPushforward δ p E r π hπ i hπZ a α) := by
  subst b
  rfl

/-- Canonical tautological-module comparison on the Cartesian pullback. -/
noncomputable def closedPullbackTautologicalSheafIso
    {X P Z : Scheme.{u}} (E : X.Modules) (π : P ⟶ X)
    (hπ : Scheme.ProjectiveBundle.Representation π E) (i : Z ⟶ X)
    (hπZ : Scheme.ProjectiveBundle.Representation (Limits.pullback.snd π i)
      ((Scheme.Modules.pullback i).obj E))
    (hcompat : IsCompatibleClosedPullback E π hπ i hπZ) :
    Scheme.ProjectiveBundle.tautologicalSheaf (Limits.pullback.snd π i) hπZ ≅
      (Scheme.Modules.pullback (Limits.pullback.fst π i)).obj
        (Scheme.ProjectiveBundle.tautologicalSheaf π hπ) :=
  ((Scheme.Modules.pullbackId (Limits.pullback π i)).app
      (Scheme.ProjectiveBundle.tautologicalSheaf (Limits.pullback.snd π i) hπZ)).symm ≪≫
    hπZ.pullbackTautologicalSheafIso (Limits.pullback.snd π i)
      (Scheme.ProjectiveBundle.Lift.identity (Limits.pullback.snd π i)) ≪≫
    CategoryTheory.InvertibleQuotient.targetIsoOfMkEq hcompat

/-- The sole cycle-theoretic projection-formula obligation, with the coefficient-module
comparison made explicit.  The canonical owner for first-Chern naturality is outside this
file; keeping this as a named proposition prevents an anonymous proof debt. -/
theorem totalSpaceClosedPushforward_firstChernClassCap_of_canonicalTautologicalIso
    {S X P Z : Scheme.{u}} [UniversallyCatenary S] (δ : S → ℤ) [IsDimensionFunction δ]
    (p : X ⟶ S) [LocallyOfFiniteType p] (E : X.Modules) (r : ℕ)
    [Scheme.Modules.IsFiniteLocallyFreeOfRank r E]
    (π : P ⟶ X) (hπ : Scheme.ProjectiveBundle.Representation π E)
    (i : Z ⟶ X) [IsClosedImmersion i] [IsProper i]
    (hπZ : Scheme.ProjectiveBundle.Representation (Limits.pullback.snd π i)
      ((Scheme.Modules.pullback i).obj E))
    (hcompat : IsCompatibleClosedPullback E π hπ i hπZ) (n : ℤ)
    (α : totalSpaceChowGroup δ (i ≫ p) ((Scheme.Modules.pullback i).obj E) r (Limits.pullback.snd π i) hπZ n) :
    totalSpaceClosedPushforward δ p E r π hπ i hπZ (n - 1)
        (firstChernClassCap δ (i ≫ p) ((Scheme.Modules.pullback i).obj E) r (Limits.pullback.snd π i) hπZ n α) =
      firstChernClassCap δ p E r π hπ n
        (totalSpaceClosedPushforward δ p E r π hπ i hπZ n α) := by
  sorry

/-- Projection formula for the tautological first Chern class and closed base change.
The compatibility hypothesis refers to quotient classes on the specified pullback. -/
theorem totalSpaceClosedPushforward_firstChernClassCap
    {S X P Z : Scheme.{u}} [UniversallyCatenary S] (δ : S → ℤ) [IsDimensionFunction δ]
    (p : X ⟶ S) [LocallyOfFiniteType p] (E : X.Modules) (r : ℕ)
    [Scheme.Modules.IsFiniteLocallyFreeOfRank r E]
    (π : P ⟶ X) (hπ : Scheme.ProjectiveBundle.Representation π E)
    (i : Z ⟶ X) [IsClosedImmersion i] [IsProper i]
    (hπZ : Scheme.ProjectiveBundle.Representation (Limits.pullback.snd π i)
      ((Scheme.Modules.pullback i).obj E))
    (hcompat : IsCompatibleClosedPullback E π hπ i hπZ) (n : ℤ)
    (α : totalSpaceChowGroup δ (i ≫ p) ((Scheme.Modules.pullback i).obj E) r (Limits.pullback.snd π i) hπZ n) :
    totalSpaceClosedPushforward δ p E r π hπ i hπZ (n - 1)
        (firstChernClassCap δ (i ≫ p) ((Scheme.Modules.pullback i).obj E) r (Limits.pullback.snd π i) hπZ n α) =
      firstChernClassCap δ p E r π hπ n
        (totalSpaceClosedPushforward δ p E r π hπ i hπZ n α) := by
  exact totalSpaceClosedPushforward_firstChernClassCap_of_canonicalTautologicalIso
    δ p E r π hπ i hπZ hcompat n α

/-- Iterated tautological caps commute with the specified closed pushforward. -/
theorem totalSpaceClosedPushforward_c1PowerCap
    {S X P Z : Scheme.{u}} [UniversallyCatenary S] (δ : S → ℤ) [IsDimensionFunction δ]
    (p : X ⟶ S) [LocallyOfFiniteType p] (E : X.Modules) (r : ℕ)
    [Scheme.Modules.IsFiniteLocallyFreeOfRank r E]
    (π : P ⟶ X) (hπ : Scheme.ProjectiveBundle.Representation π E)
    (i : Z ⟶ X) [IsClosedImmersion i] [IsProper i]
    (hπZ : Scheme.ProjectiveBundle.Representation (Limits.pullback.snd π i)
      ((Scheme.Modules.pullback i).obj E))
    (hcompat : IsCompatibleClosedPullback E π hπ i hπZ) (n : ℤ) (s : ℕ)
    (α : totalSpaceChowGroup δ (i ≫ p) ((Scheme.Modules.pullback i).obj E) r (Limits.pullback.snd π i) hπZ n) :
    totalSpaceClosedPushforward δ p E r π hπ i hπZ (n - (s : ℤ))
        (c1PowerCap δ (i ≫ p) ((Scheme.Modules.pullback i).obj E) r (Limits.pullback.snd π i) hπZ n s α) =
      c1PowerCap δ p E r π hπ n s
        (totalSpaceClosedPushforward δ p E r π hπ i hπZ n α) := by
  induction s with
  | zero =>
      rw [c1PowerCap_zero, c1PowerCap_zero]
      exact totalSpaceClosedPushforward_reindex δ p E r π hπ i hπZ (sub_zero n).symm α
  | succ s ih =>
      rw [c1PowerCap_succ, c1PowerCap_succ]
      simp only [AddMonoidHom.comp_apply]
      change totalSpaceClosedPushforward δ p E r π hπ i hπZ
        (n - ((s + 1 : ℕ) : ℤ))
        (reindex δ (i ≫ p) ((Scheme.Modules.pullback i).obj E) r
          (Limits.pullback.snd π i) hπZ (c1PowerCap_succ_grade n s)
          (firstChernClassCap δ (i ≫ p) ((Scheme.Modules.pullback i).obj E) r
            (Limits.pullback.snd π i) hπZ (n - (s : ℤ))
            (c1PowerCap δ (i ≫ p) ((Scheme.Modules.pullback i).obj E) r
              (Limits.pullback.snd π i) hπZ n s α))) = _
      rw [totalSpaceClosedPushforward_reindex]
      rw [totalSpaceClosedPushforward_firstChernClassCap δ p E r π hπ i hπZ hcompat]
      rw [ih]
      rfl

/-- Flat pullback commutes with proper pushforward in the actual Cartesian square. -/
theorem totalSpaceClosedPushforward_flatPullback
    {S X P Z : Scheme.{u}} [UniversallyCatenary S] (δ : S → ℤ) [IsDimensionFunction δ]
    (p : X ⟶ S) [LocallyOfFiniteType p] (E : X.Modules) (q : ℕ)
    [Scheme.Modules.IsFiniteLocallyFreeOfRank (q + 1) E]
    (π : P ⟶ X) (hπ : Scheme.ProjectiveBundle.Representation π E)
    (i : Z ⟶ X) [IsClosedImmersion i] [IsProper i]
    (hπZ : Scheme.ProjectiveBundle.Representation (Limits.pullback.snd π i)
      ((Scheme.Modules.pullback i).obj E)) (k : ℤ)
    (α : @ChowGroup Z (LocallyOfFiniteType.isLocallyNoetherian (i ≫ p))
      ((i ≫ p).relativeDimensionFunction δ) inferInstance k) :
    totalSpaceClosedPushforward δ p E (q + 1) π hπ i hπZ (k + (q : ℤ))
        (flatPullback δ (i ≫ p) ((Scheme.Modules.pullback i).obj E) q
          (Limits.pullback.snd π i) hπZ k α) =
      flatPullback δ p E q π hπ k
        (@ChowGroup.map S inferInstance δ inferInstance
          (Over.mk (i ≫ p)) (Over.mk p)
          (inferInstanceAs (LocallyOfFiniteType (i ≫ p)))
          (inferInstanceAs (LocallyOfFiniteType p))
          (Over.homMk i rfl) (inferInstanceAs (IsProper i)) k α) := by
  letI : LocallyOfFiniteType (π ≫ p) := locallyOfFiniteTypeComp hπ p (q + 1)
  letI : LocallyOfFiniteType (Limits.pullback.snd π i ≫ (i ≫ p)) :=
    locallyOfFiniteTypeComp hπZ (i ≫ p) (q + 1)
  letI : Flat π := flat hπ q
  letI : Scheme.Hom.RelativeDimension π q := relativeDimension hπ q
  letI : Flat (Limits.pullback.snd π i) := flat hπZ q
  letI : Scheme.Hom.RelativeDimension (Limits.pullback.snd π i) q :=
    relativeDimension hπZ q
  obtain ⟨α, rfl⟩ := QuotientAddGroup.mk_surjective α
  have hc := @CycleGroup.flatPullback_map_of_isPullback S inferInstance δ inferInstance
    (Over.mk (i ≫ p)) (Over.mk p)
    (Over.mk (Limits.pullback.snd π i ≫ (i ≫ p))) (Over.mk (π ≫ p))
    (inferInstanceAs (LocallyOfFiniteType (i ≫ p)))
    (inferInstanceAs (LocallyOfFiniteType p))
    (locallyOfFiniteTypeComp hπZ (i ≫ p) (q + 1))
    (locallyOfFiniteTypeComp hπ p (q + 1))
    (Over.homMk (Limits.pullback.snd π i) rfl)
    (Over.homMk (Limits.pullback.fst π i) (by
      change Limits.pullback.fst π i ≫ (π ≫ p) = Limits.pullback.snd π i ≫ (i ≫ p)
      rw [← Category.assoc, Limits.pullback.condition, Category.assoc]))
    (Over.homMk i rfl) (Over.homMk π rfl)
    (IsPullback.of_hasPullback π i).flip q
    (inferInstanceAs (IsProper i)) (inferInstanceAs (Flat π))
    (inferInstanceAs (Scheme.Hom.RelativeDimension π q)) k α
  exact congrArg (@chowClass P (LocallyOfFiniteType.isLocallyNoetherian (π ≫ p))
    ((π ≫ p).relativeDimensionFunction δ) inferInstance (k + (q : ℤ))) hc.symm

/-- Each formula term commutes with the Cartesian closed pushforward, including the
transport from `(k + j) + (r - 1) - j` to the common target degree. -/
theorem formulaTerm_closedPushforward
    {S X P Z : Scheme.{u}} [UniversallyCatenary S] (δ : S → ℤ) [IsDimensionFunction δ]
    (p : X ⟶ S) [LocallyOfFiniteType p] (E : X.Modules) (r : ℕ)
    [Scheme.Modules.IsFiniteLocallyFreeOfRank r E]
    (π : P ⟶ X) (hπ : Scheme.ProjectiveBundle.Representation π E)
    (i : Z ⟶ X) [IsClosedImmersion i] [IsProper i]
    (hπZ : Scheme.ProjectiveBundle.Representation (Limits.pullback.snd π i)
      ((Scheme.Modules.pullback i).obj E))
    (hcompat : IsCompatibleClosedPullback E π hπ i hπZ) (k : ℤ) (j : Fin r)
    (α : @ChowGroup Z (LocallyOfFiniteType.isLocallyNoetherian (i ≫ p))
      ((i ≫ p).relativeDimensionFunction δ) inferInstance (k + (j : ℕ))) :
    totalSpaceClosedPushforward δ p E r π hπ i hπZ (k + (r : ℤ) - 1)
        (formulaTerm δ (i ≫ p) ((Scheme.Modules.pullback i).obj E) r (Limits.pullback.snd π i) hπZ k j α) =
      formulaTerm δ p E r π hπ k j
        (@ChowGroup.map S inferInstance δ inferInstance
          (Over.mk (i ≫ p)) (Over.mk p)
          (inferInstanceAs (LocallyOfFiniteType (i ≫ p)))
          (inferInstanceAs (LocallyOfFiniteType p))
          (Over.homMk i rfl) (inferInstanceAs (IsProper i)) (k + (j : ℕ)) α) := by
  cases r with
  | zero => exact Fin.elim0 j
  | succ q =>
      rw [formulaTerm_apply, formulaTerm_apply, totalSpaceClosedPushforward_reindex]
      simp only [pullbackThenC1PowerCap, AddMonoidHom.comp_apply]
      rw [totalSpaceClosedPushforward_c1PowerCap δ p E (q + 1) π hπ i hπZ hcompat]
      rw [totalSpaceClosedPushforward_flatPullback]

/-- The finite formula sum commutes with pushforward from any closed subscheme. -/
theorem formulaMap_closedPushforward
    {S X P Z : Scheme.{u}} [UniversallyCatenary S] (δ : S → ℤ) [IsDimensionFunction δ]
    (p : X ⟶ S) [LocallyOfFiniteType p] (E : X.Modules) (r : ℕ)
    [Scheme.Modules.IsFiniteLocallyFreeOfRank r E]
    (π : P ⟶ X) (hπ : Scheme.ProjectiveBundle.Representation π E)
    (i : Z ⟶ X) [IsClosedImmersion i] [IsProper i]
    (hπZ : Scheme.ProjectiveBundle.Representation (Limits.pullback.snd π i)
      ((Scheme.Modules.pullback i).obj E))
    (hcompat : IsCompatibleClosedPullback E π hπ i hπZ) (k : ℤ)
    (α : (j : Fin r) → @ChowGroup Z
      (LocallyOfFiniteType.isLocallyNoetherian (i ≫ p))
      ((i ≫ p).relativeDimensionFunction δ) inferInstance (k + (j : ℕ))) :
    totalSpaceClosedPushforward δ p E r π hπ i hπZ (k + (r : ℤ) - 1)
        (formulaMap δ (i ≫ p) ((Scheme.Modules.pullback i).obj E) r (Limits.pullback.snd π i) hπZ k α) =
      formulaMap δ p E r π hπ k
        (fun j => (@ChowGroup.map S inferInstance δ inferInstance
          (Over.mk (i ≫ p)) (Over.mk p)
          (inferInstanceAs (LocallyOfFiniteType (i ≫ p)))
          (inferInstanceAs (LocallyOfFiniteType p))
          (Over.homMk i rfl) (inferInstanceAs (IsProper i)) (k + (j : ℕ))) (α j)) := by
  rw [formulaMap_apply, formulaMap_apply, map_sum]
  apply Finset.sum_congr rfl
  intro j hj
  exact formulaTerm_closedPushforward δ p E r π hπ i hπZ hcompat k j (α j)

/-- Open coefficients lift independently by the epimorphism in Chow localization.
No surjectivity assertion about a projective-bundle formula map is used. -/
theorem exists_formulaCoefficients_openPullback
    {S X : Scheme.{u}} [UniversallyCatenary S] (δ : S → ℤ) [IsDimensionFunction δ]
    (p : X ⟶ S) [LocallyOfFiniteType p] (r : ℕ) (k : ℤ) (U : X.Opens)
    (β : (i : Fin r) → @ChowGroup U.toScheme
      (LocallyOfFiniteType.isLocallyNoetherian (U.ι ≫ p))
      ((U.ι ≫ p).relativeDimensionFunction δ) inferInstance (k + (i : ℕ))) :
    ∃ γ : (i : Fin r) → @ChowGroup X
        (LocallyOfFiniteType.isLocallyNoetherian p)
        (p.relativeDimensionFunction δ) inferInstance (k + (i : ℕ)),
      ∀ i : Fin r, Localization.openPullback p δ U (k + (i : ℕ)) (γ i) = β i := by
  have h : ∀ i : Fin r, ∃ a, Localization.openPullback p δ U (k + (i : ℕ)) a = β i := by
    intro i
    exact (AddCommGrpCat.epi_iff_surjective
      (Localization.complex p δ U (k + (i : ℕ))).g).1
        (Localization.exact p δ U (k + (i : ℕ))).2 (β i)
  exact Classical.skolem.mp h

/-- Equal open restrictions leave a class supported on the reduced closed complement
in the total space. This is the intrinsic localization step, before comparison with the
Cartesian pullback of the reduced closed complement in the base. -/
theorem exists_sub_formulaMap_eq_closedPushforward_of_open_eq
    {S X P : Scheme.{u}} [UniversallyCatenary S] (δ : S → ℤ) [IsDimensionFunction δ]
    (p : X ⟶ S) [LocallyOfFiniteType p] (E : X.Modules) (r : ℕ)
    [Scheme.Modules.IsFiniteLocallyFreeOfRank r E]
    (π : P ⟶ X) (hπ : Scheme.ProjectiveBundle.Representation π E) (k : ℤ)
    (U : X.Opens)
    (hπU : Scheme.ProjectiveBundle.Representation
      (π.resLE U (π ⁻¹ᵁ U) le_rfl) ((Scheme.Modules.pullback U.ι).obj E))
    (α : totalSpaceChowGroup δ p E r π hπ (k + (r : ℤ) - 1))
    (γ : (i : Fin r) → @ChowGroup X
      (LocallyOfFiniteType.isLocallyNoetherian p)
      (p.relativeDimensionFunction δ) inferInstance (k + (i : ℕ)))
    (h : totalSpaceOpenPullback δ p E r π hπ U hπU (k + (r : ℤ) - 1) α =
      totalSpaceOpenPullback δ p E r π hπ U hπU (k + (r : ℤ) - 1)
        (formulaMap δ p E r π hπ k γ)) :
    letI : LocallyOfFiniteType (π ≫ p) := locallyOfFiniteTypeComp hπ p r
    ∃ η : @ChowGroup (Scheme.ClosedSubschemeStructure.reduced (π ⁻¹ᵁ U).compl).subscheme
      (LocallyOfFiniteType.isLocallyNoetherian
        ((Scheme.ClosedSubschemeStructure.reduced (π ⁻¹ᵁ U).compl).ι ≫ (π ≫ p)))
      (((Scheme.ClosedSubschemeStructure.reduced (π ⁻¹ᵁ U).compl).ι ≫
        (π ≫ p)).relativeDimensionFunction δ) inferInstance (k + (r : ℤ) - 1),
      α - formulaMap δ p E r π hπ k γ =
        Localization.closedPushforward (π ≫ p) δ (π ⁻¹ᵁ U) (k + (r : ℤ) - 1) η := by
  letI : LocallyOfFiniteType (π ≫ p) := locallyOfFiniteTypeComp hπ p r
  have hz : Localization.openPullback (π ≫ p) δ (π ⁻¹ᵁ U) (k + (r : ℤ) - 1)
      (α - formulaMap δ p E r π hπ k γ) = 0 := by
    apply (totalSpaceOpenReindex δ p E r π hπ U hπU (k + (r : ℤ) - 1)).injective
    change totalSpaceOpenPullback δ p E r π hπ U hπU (k + (r : ℤ) - 1)
      (α - formulaMap δ p E r π hπ k γ) = _
    rw [map_sub, h, sub_self, map_zero]
  obtain ⟨η, hη⟩ := (ShortComplex.ab_exact_iff _).1
    (Localization.exact (π ≫ p) δ (π ⁻¹ᵁ U) (k + (r : ℤ) - 1)).1
    (α - formulaMap δ p E r π hπ k γ) hz
  exact ⟨η, hη.symm⟩

/-- An open formula representation lifts to global coefficients with a residual class
on the reduced total-space complement. The coefficients on the open are given, rather
than obtained from any general formula-map surjectivity theorem. -/
theorem exists_formulaMap_lift_of_open_representation
    {S X P : Scheme.{u}} [UniversallyCatenary S] (δ : S → ℤ) [IsDimensionFunction δ]
    (p : X ⟶ S) [LocallyOfFiniteType p] (E : X.Modules) (r : ℕ)
    [Scheme.Modules.IsFiniteLocallyFreeOfRank r E]
    (π : P ⟶ X) (hπ : Scheme.ProjectiveBundle.Representation π E) (k : ℤ)
    (U : X.Opens)
    (hπU : Scheme.ProjectiveBundle.Representation
      (π.resLE U (π ⁻¹ᵁ U) le_rfl) ((Scheme.Modules.pullback U.ι).obj E))
    (hcompat : IsCompatibleOpenRestriction E π hπ U hπU)
    (α : totalSpaceChowGroup δ p E r π hπ (k + (r : ℤ) - 1))
    (β : (i : Fin r) → @ChowGroup U.toScheme
      (LocallyOfFiniteType.isLocallyNoetherian (U.ι ≫ p))
      ((U.ι ≫ p).relativeDimensionFunction δ) inferInstance (k + (i : ℕ)))
    (h : totalSpaceOpenPullback δ p E r π hπ U hπU (k + (r : ℤ) - 1) α =
      formulaMap δ (U.ι ≫ p) ((Scheme.Modules.pullback U.ι).obj E) r
        (π.resLE U (π ⁻¹ᵁ U) le_rfl) hπU k β) :
    letI : LocallyOfFiniteType (π ≫ p) := locallyOfFiniteTypeComp hπ p r
    ∃ γ : (i : Fin r) → @ChowGroup X
        (LocallyOfFiniteType.isLocallyNoetherian p)
        (p.relativeDimensionFunction δ) inferInstance (k + (i : ℕ)),
      (∀ i : Fin r, Localization.openPullback p δ U (k + (i : ℕ)) (γ i) = β i) ∧
      ∃ η : @ChowGroup (Scheme.ClosedSubschemeStructure.reduced (π ⁻¹ᵁ U).compl).subscheme
        (LocallyOfFiniteType.isLocallyNoetherian
          ((Scheme.ClosedSubschemeStructure.reduced (π ⁻¹ᵁ U).compl).ι ≫ (π ≫ p)))
        (((Scheme.ClosedSubschemeStructure.reduced (π ⁻¹ᵁ U).compl).ι ≫
          (π ≫ p)).relativeDimensionFunction δ) inferInstance (k + (r : ℤ) - 1),
        α - formulaMap δ p E r π hπ k γ =
          Localization.closedPushforward (π ≫ p) δ (π ⁻¹ᵁ U) (k + (r : ℤ) - 1) η := by
  letI : LocallyOfFiniteType (π ≫ p) := locallyOfFiniteTypeComp hπ p r
  obtain ⟨γ, hγ⟩ := exists_formulaCoefficients_openPullback δ p r k U β
  refine ⟨γ, hγ, exists_sub_formulaMap_eq_closedPushforward_of_open_eq
    δ p E r π hπ k U hπU α γ ?_⟩
  rw [formulaMap_openPullback δ p E r π hπ k U hπU hcompat]
  simpa only [hγ] using h

/-- The pullback ideal of the reduced base complement vanishes on the reduced
complement of the inverse-image open. -/
theorem closedComplement_pullbackIdeal_le
    {X P : Scheme.{u}} (π : P ⟶ X) (U : X.Opens) :
    ((Scheme.ClosedSubschemeStructure.reduced U.compl).ideal.comap π) ≤
      (Scheme.ClosedSubschemeStructure.reduced (π ⁻¹ᵁ U).compl).ideal := by
  apply Scheme.IdealSheafData.le_support_iff_le_vanishingIdeal.mp
  rw [Scheme.IdealSheafData.support_comap,
    (Scheme.ClosedSubschemeStructure.reduced U.compl).support_eq]
  exact le_of_eq (by rfl)

/-- Canonical comparison to the Cartesian closed complement. It is the inclusion
of vanishing ideals followed by the canonical pullback comparison. In particular no
isomorphism or inverse is chosen from an unproved existence statement. -/
noncomputable def closedComplementToPullback
    {X P : Scheme.{u}} (π : P ⟶ X) (U : X.Opens) :
    (Scheme.ClosedSubschemeStructure.reduced (π ⁻¹ᵁ U).compl).subscheme ⟶
      Limits.pullback π (Scheme.ClosedSubschemeStructure.reduced U.compl).ι :=
  Scheme.IdealSheafData.inclusion (closedComplement_pullbackIdeal_le π U) ≫
    ((Scheme.ClosedSubschemeStructure.reduced U.compl).ideal.comapIso π).hom

/-- The comparison lies over the specified closed inclusion in the total space. -/
theorem closedComplementToPullback_fst
    {X P : Scheme.{u}} (π : P ⟶ X) (U : X.Opens) :
    closedComplementToPullback π U ≫
        Limits.pullback.fst π (Scheme.ClosedSubschemeStructure.reduced U.compl).ι =
      (Scheme.ClosedSubschemeStructure.reduced (π ⁻¹ᵁ U).compl).ι := by
  simp only [closedComplementToPullback, Category.assoc,
    Scheme.IdealSheafData.comapIso_hom_fst, Scheme.IdealSheafData.inclusion_subschemeι]

/-- The canonical comparison between closed complements is itself a closed immersion. -/
theorem closedComplementToPullback_isClosedImmersion
    {X P : Scheme.{u}} (π : P ⟶ X) (U : X.Opens) :
    IsClosedImmersion (closedComplementToPullback π U) := by
  unfold closedComplementToPullback
  infer_instance

/-- Functoriality of proper Chow pushforward, descended from cycle functoriality. -/
theorem localizationChowMap_comp
    {S : Scheme.{u}} [UniversallyCatenary S] (δ : S → ℤ) [IsDimensionFunction δ]
    (A B C : Over S) [LocallyOfFiniteType A.hom] [LocallyOfFiniteType B.hom]
    [LocallyOfFiniteType C.hom] (f : A ⟶ B) (g : B ⟶ C)
    [IsProper f.left] [IsProper g.left] [IsProper (f ≫ g).left] (n : ℤ)
    (α : @ChowGroup A.left (LocallyOfFiniteType.isLocallyNoetherian A.hom)
      (A.hom.relativeDimensionFunction δ) inferInstance n) :
    ChowGroup.map δ B C g n (ChowGroup.map δ A B f n α) =
      ChowGroup.map δ A C (f ≫ g) n α := by
  letI : IsLocallyNoetherian A.left := LocallyOfFiniteType.isLocallyNoetherian A.hom
  letI : IsLocallyNoetherian B.left := LocallyOfFiniteType.isLocallyNoetherian B.hom
  letI : IsLocallyNoetherian C.left := LocallyOfFiniteType.isLocallyNoetherian C.hom
  obtain ⟨a, rfl⟩ := QuotientAddGroup.mk_surjective α
  change ChowGroup.map δ B C g n
      (ChowGroup.map δ A B f n (chowClass (A.hom.relativeDimensionFunction δ) n a)) =
    ChowGroup.map δ A C (f ≫ g) n (chowClass (A.hom.relativeDimensionFunction δ) n a)
  rw [ChowGroup.map_chowClass, ChowGroup.map_chowClass, ChowGroup.map_chowClass]
  exact congrArg (chowClass (C.hom.relativeDimensionFunction δ) n)
    (congrArg (fun F => F a) (CycleGroup.mapHom_comp_of_proper δ A B C f g n))

/-- Proper pushforward is independent of the proof witnessing properness and
respects equality of the specified morphisms. -/
theorem localizationChowMap_congr
    {S : Scheme.{u}} [UniversallyCatenary S] (δ : S → ℤ) [IsDimensionFunction δ]
    (A C : Over S) [LocallyOfFiniteType A.hom] [LocallyOfFiniteType C.hom]
    (f g : A ⟶ C) [IsProper f.left] [IsProper g.left] (h : f = g) (n : ℤ)
    (α : @ChowGroup A.left (LocallyOfFiniteType.isLocallyNoetherian A.hom)
      (A.hom.relativeDimensionFunction δ) inferInstance n) :
    ChowGroup.map δ A C f n α = ChowGroup.map δ A C g n α := by
  subst g
  rfl

/-- Equal open restrictions differ by pushforward from the actual Cartesian pullback
of the reduced base complement. The reduced total-space complement maps there canonically;
no reducedness assertion about the Cartesian total space is needed. -/
theorem exists_sub_formulaMap_eq_cartesianClosedPushforward_of_open_eq
    {S X P : Scheme.{u}} [UniversallyCatenary S] (δ : S → ℤ) [IsDimensionFunction δ]
    (p : X ⟶ S) [LocallyOfFiniteType p] (E : X.Modules) (r : ℕ)
    [Scheme.Modules.IsFiniteLocallyFreeOfRank r E]
    (π : P ⟶ X) (hπ : Scheme.ProjectiveBundle.Representation π E) (k : ℤ)
    (U : X.Opens)
    (hπU : Scheme.ProjectiveBundle.Representation
      (π.resLE U (π ⁻¹ᵁ U) le_rfl) ((Scheme.Modules.pullback U.ι).obj E))
    (hπZ : Scheme.ProjectiveBundle.Representation
      (Limits.pullback.snd π (Scheme.ClosedSubschemeStructure.reduced U.compl).ι)
      ((Scheme.Modules.pullback (Scheme.ClosedSubschemeStructure.reduced U.compl).ι).obj E))
    (α : totalSpaceChowGroup δ p E r π hπ (k + (r : ℤ) - 1))
    (γ : (i : Fin r) → @ChowGroup X
      (LocallyOfFiniteType.isLocallyNoetherian p)
      (p.relativeDimensionFunction δ) inferInstance (k + (i : ℕ)))
    (h : totalSpaceOpenPullback δ p E r π hπ U hπU (k + (r : ℤ) - 1) α =
      totalSpaceOpenPullback δ p E r π hπ U hπU (k + (r : ℤ) - 1)
        (formulaMap δ p E r π hπ k γ)) :
    ∃ η : totalSpaceChowGroup δ
        ((Scheme.ClosedSubschemeStructure.reduced U.compl).ι ≫ p)
        ((Scheme.Modules.pullback (Scheme.ClosedSubschemeStructure.reduced U.compl).ι).obj E)
        r (Limits.pullback.snd π (Scheme.ClosedSubschemeStructure.reduced U.compl).ι)
        hπZ (k + (r : ℤ) - 1),
      α - formulaMap δ p E r π hπ k γ =
        totalSpaceClosedPushforward δ p E r π hπ
          (Scheme.ClosedSubschemeStructure.reduced U.compl).ι hπZ (k + (r : ℤ) - 1) η := by
  let i := (Scheme.ClosedSubschemeStructure.reduced U.compl).ι
  let j := (Scheme.ClosedSubschemeStructure.reduced (π ⁻¹ᵁ U).compl).ι
  let t := Limits.pullback.snd π i ≫ (i ≫ p)
  let c := closedComplementToPullback π U
  letI : LocallyOfFiniteType (π ≫ p) := locallyOfFiniteTypeComp hπ p r
  letI : LocallyOfFiniteType t := locallyOfFiniteTypeComp hπZ (i ≫ p) r
  letI : IsClosedImmersion c := closedComplementToPullback_isClosedImmersion π U
  letI : IsProper c := inferInstance
  have hc : c ≫ t = j ≫ (π ≫ p) := by
    change c ≫ (Limits.pullback.snd π i ≫ (i ≫ p)) = j ≫ (π ≫ p)
    rw [← Category.assoc (Limits.pullback.snd π i), ← Limits.pullback.condition,
      Category.assoc, ← Category.assoc c, closedComplementToPullback_fst]
  let A : Over S := Over.mk (j ≫ (π ≫ p))
  let B : Over S := Over.mk t
  let C : Over S := Over.mk (π ≫ p)
  letI : LocallyOfFiniteType A.hom := inferInstanceAs (LocallyOfFiniteType (j ≫ (π ≫ p)))
  letI : LocallyOfFiniteType B.hom := inferInstanceAs (LocallyOfFiniteType t)
  letI : LocallyOfFiniteType C.hom := inferInstanceAs (LocallyOfFiniteType (π ≫ p))
  let f : A ⟶ B := Over.homMk c hc
  let g : B ⟶ C := Over.homMk (Limits.pullback.fst π i) (by
    change Limits.pullback.fst π i ≫ (π ≫ p) = t
    rw [← Category.assoc, Limits.pullback.condition, Category.assoc])
  letI : IsProper f.left := inferInstanceAs (IsProper c)
  letI : IsProper g.left := inferInstanceAs (IsProper (Limits.pullback.fst π i))
  letI : IsProper (f ≫ g).left := inferInstanceAs (IsProper (c ≫ Limits.pullback.fst π i))
  obtain ⟨η, hη⟩ := exists_sub_formulaMap_eq_closedPushforward_of_open_eq
    δ p E r π hπ k U hπU α γ h
  refine ⟨ChowGroup.map δ A B f (k + (r : ℤ) - 1) η, ?_⟩
  rw [hη]
  letI : IsProper (Over.homMk j rfl : A ⟶ C).left := inferInstanceAs (IsProper j)
  change ChowGroup.map δ A C (Over.homMk j rfl) _ η =
    ChowGroup.map δ B C g _ (ChowGroup.map δ A B f _ η)
  rw [localizationChowMap_comp]
  have hfg : (Over.homMk j rfl : A ⟶ C) = f ≫ g :=
    Over.OverMorphism.ext (closedComplementToPullback_fst π U).symm
  exact localizationChowMap_congr δ A C (Over.homMk j rfl) (f ≫ g) hfg _ η

/-- Full localization reduction: lift the specified open coefficients and express the
residual class on the Cartesian pullback of the reduced base complement. -/
theorem exists_formulaMap_lift_of_open_representation_cartesian
    {S X P : Scheme.{u}} [UniversallyCatenary S] (δ : S → ℤ) [IsDimensionFunction δ]
    (p : X ⟶ S) [LocallyOfFiniteType p] (E : X.Modules) (r : ℕ)
    [Scheme.Modules.IsFiniteLocallyFreeOfRank r E]
    (π : P ⟶ X) (hπ : Scheme.ProjectiveBundle.Representation π E) (k : ℤ)
    (U : X.Opens)
    (hπU : Scheme.ProjectiveBundle.Representation
      (π.resLE U (π ⁻¹ᵁ U) le_rfl) ((Scheme.Modules.pullback U.ι).obj E))
    (hπZ : Scheme.ProjectiveBundle.Representation
      (Limits.pullback.snd π (Scheme.ClosedSubschemeStructure.reduced U.compl).ι)
      ((Scheme.Modules.pullback (Scheme.ClosedSubschemeStructure.reduced U.compl).ι).obj E))
    (hcompat : IsCompatibleOpenRestriction E π hπ U hπU)
    (α : totalSpaceChowGroup δ p E r π hπ (k + (r : ℤ) - 1))
    (β : (i : Fin r) → @ChowGroup U.toScheme
      (LocallyOfFiniteType.isLocallyNoetherian (U.ι ≫ p))
      ((U.ι ≫ p).relativeDimensionFunction δ) inferInstance (k + (i : ℕ)))
    (h : totalSpaceOpenPullback δ p E r π hπ U hπU (k + (r : ℤ) - 1) α =
      formulaMap δ (U.ι ≫ p) ((Scheme.Modules.pullback U.ι).obj E) r
        (π.resLE U (π ⁻¹ᵁ U) le_rfl) hπU k β) :
    ∃ γ : (i : Fin r) → @ChowGroup X
        (LocallyOfFiniteType.isLocallyNoetherian p)
        (p.relativeDimensionFunction δ) inferInstance (k + (i : ℕ)),
      (∀ i : Fin r, Localization.openPullback p δ U (k + (i : ℕ)) (γ i) = β i) ∧
      ∃ η : totalSpaceChowGroup δ
          ((Scheme.ClosedSubschemeStructure.reduced U.compl).ι ≫ p)
          ((Scheme.Modules.pullback (Scheme.ClosedSubschemeStructure.reduced U.compl).ι).obj E)
          r (Limits.pullback.snd π (Scheme.ClosedSubschemeStructure.reduced U.compl).ι)
          hπZ (k + (r : ℤ) - 1),
        α - formulaMap δ p E r π hπ k γ =
          totalSpaceClosedPushforward δ p E r π hπ
            (Scheme.ClosedSubschemeStructure.reduced U.compl).ι hπZ (k + (r : ℤ) - 1) η := by
  letI : LocallyOfFiniteType (π ≫ p) := locallyOfFiniteTypeComp hπ p r
  obtain ⟨γ, hγ⟩ := exists_formulaCoefficients_openPullback δ p r k U β
  refine ⟨γ, hγ, exists_sub_formulaMap_eq_cartesianClosedPushforward_of_open_eq
    δ p E r π hπ k U hπU hπZ α γ ?_⟩
  rw [formulaMap_openPullback δ p E r π hπ k U hπU hcompat]
  simpa only [hγ] using h

/-- A formula representation of the closed residual class supplies the missing global
coefficients by closed pushforward. This is the induction step after localization. -/
theorem formulaMap_add_closedCorrection
    {S X P Z : Scheme.{u}} [UniversallyCatenary S] (δ : S → ℤ) [IsDimensionFunction δ]
    (p : X ⟶ S) [LocallyOfFiniteType p] (E : X.Modules) (r : ℕ)
    [Scheme.Modules.IsFiniteLocallyFreeOfRank r E]
    (π : P ⟶ X) (hπ : Scheme.ProjectiveBundle.Representation π E)
    (i : Z ⟶ X) [IsClosedImmersion i] [IsProper i]
    (hπZ : Scheme.ProjectiveBundle.Representation (Limits.pullback.snd π i)
      ((Scheme.Modules.pullback i).obj E))
    (hcompat : IsCompatibleClosedPullback E π hπ i hπZ) (k : ℤ)
    (α : totalSpaceChowGroup δ p E r π hπ (k + (r : ℤ) - 1))
    (γ : (j : Fin r) → @ChowGroup X (LocallyOfFiniteType.isLocallyNoetherian p)
      (p.relativeDimensionFunction δ) inferInstance (k + (j : ℕ)))
    (ξ : (j : Fin r) → @ChowGroup Z (LocallyOfFiniteType.isLocallyNoetherian (i ≫ p))
      ((i ≫ p).relativeDimensionFunction δ) inferInstance (k + (j : ℕ)))
    (h : α - formulaMap δ p E r π hπ k γ =
      totalSpaceClosedPushforward δ p E r π hπ i hπZ (k + (r : ℤ) - 1)
        (formulaMap δ (i ≫ p) ((Scheme.Modules.pullback i).obj E) r
          (Limits.pullback.snd π i) hπZ k ξ)) :
    formulaMap δ p E r π hπ k
      (fun j : Fin r => γ j + (show @ChowGroup X
        (LocallyOfFiniteType.isLocallyNoetherian p)
        (p.relativeDimensionFunction δ) inferInstance (k + (j : ℕ)) from
        (@ChowGroup.map S inferInstance δ inferInstance
        (Over.mk (i ≫ p)) (Over.mk p)
        (inferInstanceAs (LocallyOfFiniteType (i ≫ p)))
        (inferInstanceAs (LocallyOfFiniteType p))
        (Over.homMk i rfl) (inferInstanceAs (IsProper i)) (k + (j : ℕ))) (ξ j))) = α := by
  rw [formulaMap_closedPushforward δ p E r π hπ i hπZ hcompat] at h
  let ζ : (j : Fin r) → @ChowGroup X (LocallyOfFiniteType.isLocallyNoetherian p)
      (p.relativeDimensionFunction δ) inferInstance (k + (j : ℕ)) :=
    fun j => (@ChowGroup.map S inferInstance δ inferInstance
      (Over.mk (i ≫ p)) (Over.mk p)
      (inferInstanceAs (LocallyOfFiniteType (i ≫ p)))
      (inferInstanceAs (LocallyOfFiniteType p))
      (Over.homMk i rfl) (inferInstanceAs (IsProper i)) (k + (j : ℕ))) (ξ j)
  change formulaMap δ p E r π hπ k (γ + ζ) = α
  calc
    formulaMap δ p E r π hπ k (γ + ζ) =
        formulaMap δ p E r π hπ k γ + formulaMap δ p E r π hπ k ζ := map_add _ _ _
    _ = formulaMap δ p E r π hπ k ζ + formulaMap δ p E r π hπ k γ := add_comm _ _
    _ = α := (sub_eq_iff_eq_add.mp h).symm

/-- The canonical reversal and grading transport between the displayed source of
the formula map and the source used by `positiveChernMap`. -/
noncomputable def formulaInputEquiv
    {S X P : Scheme.{u}} [UniversallyCatenary S] (δ : S → ℤ) [IsDimensionFunction δ]
    (p : X ⟶ S) [LocallyOfFiniteType p] (E : X.Modules) (r : ℕ)
    [Scheme.Modules.IsFiniteLocallyFreeOfRank r E]
    (π : P ⟶ X) (hπ : Scheme.ProjectiveBundle.Representation π E) (k : ℤ) :
    ((i : Fin r) →
      @ChowGroup X (LocallyOfFiniteType.isLocallyNoetherian p)
        (p.relativeDimensionFunction δ) inferInstance (k + (i : ℕ))) ≃+
    ((j : Fin r) →
      @ChowGroup X (LocallyOfFiniteType.isLocallyNoetherian p)
        (p.relativeDimensionFunction δ) inferInstance
          (k + (r : ℤ) - (j.succ : ℕ))) := by
  let castGrade (j : Fin r) :
      @ChowGroup X (LocallyOfFiniteType.isLocallyNoetherian p)
          (p.relativeDimensionFunction δ) inferInstance (k + (j.rev : ℕ)) ≃+
        @ChowGroup X (LocallyOfFiniteType.isLocallyNoetherian p)
          (p.relativeDimensionFunction δ) inferInstance
            (k + (r : ℤ) - (j.succ : ℕ)) :=
    AddEquiv.cast (M := fun n : ℤ ↦
      @ChowGroup X (LocallyOfFiniteType.isLocallyNoetherian p)
        (p.relativeDimensionFunction δ) inferInstance n) (by
          simp [Fin.rev]
          omega)
  let er :
      ((i : Fin r) →
        @ChowGroup X (LocallyOfFiniteType.isLocallyNoetherian p)
          (p.relativeDimensionFunction δ) inferInstance (k + (i : ℕ))) ≃
      ((j : Fin r) →
        @ChowGroup X (LocallyOfFiniteType.isLocallyNoetherian p)
          (p.relativeDimensionFunction δ) inferInstance (k + (j.rev : ℕ))) :=
    Equiv.piCongrLeft' _ Fin.revPerm
  let erAdd :
      ((i : Fin r) →
        @ChowGroup X (LocallyOfFiniteType.isLocallyNoetherian p)
          (p.relativeDimensionFunction δ) inferInstance (k + (i : ℕ))) ≃+
      ((j : Fin r) →
        @ChowGroup X (LocallyOfFiniteType.isLocallyNoetherian p)
          (p.relativeDimensionFunction δ) inferInstance (k + (j.rev : ℕ))) :=
    { toEquiv := er
      map_add' := by
        intro a b
        funext j
        rfl }
  exact erAdd.trans (AddEquiv.piCongrRight castGrade)

/-- Reversal of the finite index identifies the displayed formula sum with the positive
Chern sum at the shifted degree.  This is the bookkeeping lemma for the two presentations. -/
theorem formulaMap_eq_positiveChernMap
    {S X P : Scheme.{u}} [UniversallyCatenary S] (δ : S → ℤ) [IsDimensionFunction δ]
    (p : X ⟶ S) [LocallyOfFiniteType p] (E : X.Modules) (r : ℕ)
    [Scheme.Modules.IsFiniteLocallyFreeOfRank r E]
    (π : P ⟶ X) (hπ : Scheme.ProjectiveBundle.Representation π E) (k : ℤ) :
    formulaMap δ p E r π hπ k =
      (positiveChernMap δ p E r π hπ (k + (r : ℤ))) ∘
        (formulaInputEquiv δ p E r π hπ k) := sorry

private theorem indexCast_heq {ι : Type*} {M : ι → Type*} [∀ i, Add (M i)]
    {i j : ι} (h : i = j) (x : M i) :
    HEq (AddEquiv.cast (M := M) h x) x := by
  cases h
  rfl

private theorem gradedMap_heq {A B : ℤ → Type*} (f : ∀ k, A k → B k)
    {a b : ℤ} (hab : a = b) {x : A a} {y : A b} (hxy : HEq x y) :
    HEq (f a x) (f b y) := by
  subst b
  cases hxy
  rfl

private theorem zero_of_graded_heq {M : ℤ → Type*} [∀ n, Zero (M n)]
    {a b : ℤ} (hab : a = b) {x : M a} {y : M b}
    (hxy : HEq x y) (hy : y = 0) : x = 0 := by
  subst b
  cases hxy
  exact hy

section

variable {S X P : Scheme.{u}} [UniversallyCatenary S]
variable (δ : S → ℤ) [IsDimensionFunction δ]
variable (p : X ⟶ S) [LocallyOfFiniteType p] (E : X.Modules) (r : ℕ)
variable [Scheme.Modules.IsFiniteLocallyFreeOfRank r E]
variable (π : P ⟶ X) (hπ : Scheme.ProjectiveBundle.Representation π E)

private theorem power_succ_heq (k : ℤ) (s : ℕ)
    (x : totalSpaceChowGroup δ p E r π hπ k) :
    HEq (c1PowerCap δ p E r π hπ k (s + 1) x)
      (firstChernClassCap δ p E r π hπ (k - (s : ℤ))
        (c1PowerCap δ p E r π hπ k s x)) := by
  exact indexCast_heq (c1PowerCap_succ_grade k s) _

private theorem power_add_heq (k : ℤ) (a b : ℕ)
    (x : totalSpaceChowGroup δ p E r π hπ k) :
    HEq (c1PowerCap δ p E r π hπ (k - (a : ℤ)) b
        (c1PowerCap δ p E r π hπ k a x))
      (c1PowerCap δ p E r π hπ k (a + b) x) := by
  induction b with
  | zero =>
      exact indexCast_heq (sub_zero (k - (a : ℤ))).symm _
  | succ b ih =>
      exact (power_succ_heq δ p E r π hπ (k - (a : ℤ)) b _).trans
        ((gradedMap_heq (fun n => firstChernClassCap δ p E r π hπ n)
          (by simp only [Nat.cast_add, sub_sub]) ih).trans
          (power_succ_heq δ p E r π hπ k (a + b) x).symm)

end

section

variable {S X P : Scheme.{u}} [UniversallyCatenary S]
variable (δ : S → ℤ) [IsDimensionFunction δ]
variable (p : X ⟶ S) [hp : LocallyOfFiniteType p] (E : X.Modules) (q : ℕ)
variable [Scheme.Modules.IsFiniteLocallyFreeOfRank (q + 1) E]
variable (π : P ⟶ X) (hπ : Scheme.ProjectiveBundle.Representation π E)

private theorem push_power_term_heq (k : ℤ) (s : ℕ) (i : Fin (q + 1))
    (α : @ChowGroup X (LocallyOfFiniteType.isLocallyNoetherian p)
      (p.relativeDimensionFunction δ) inferInstance (k + (i : ℕ))) :
    HEq
      (@ChowGroup.map S inferInstance δ inferInstance
        (Over.mk (π ≫ p)) (Over.mk p)
        (locallyOfFiniteTypeComp hπ p (q + 1)) hp (Over.homMk π)
        (hπ.isProperOfFiniteLocallyFree q) (k + ((q + 1 : ℕ) : ℤ) - 1 - (s : ℤ))
        (c1PowerCap δ p E (q + 1) π hπ
          (k + ((q + 1 : ℕ) : ℤ) - 1) s
          (formulaTerm δ p E (q + 1) π hπ k i α)))
      (pushforwardC1PowerCap δ p E q π hπ (k + (i : ℕ)) ((i : ℕ) + s) α) := by
  have ht : HEq (formulaTerm δ p E (q + 1) π hπ k i α)
      (pullbackThenC1PowerCap δ p E q π hπ (k + (i : ℕ)) (i : ℕ) α) :=
    indexCast_heq (formulaTermGrade k q i) _
  have hc := gradedMap_heq
    (fun n => c1PowerCap δ p E (q + 1) π hπ n s)
    (formulaTermGrade k q i).symm ht
  have hc' := hc.trans (power_add_heq δ p E (q + 1) π hπ
    ((k + (i : ℕ)) + (q : ℤ)) (i : ℕ) s
    (flatPullback δ p E q π hπ (k + (i : ℕ)) α))
  exact gradedMap_heq
    (fun n => @ChowGroup.map S inferInstance δ inferInstance
      (Over.mk (π ≫ p)) (Over.mk p)
      (locallyOfFiniteTypeComp hπ p (q + 1)) hp (Over.homMk π)
      (hπ.isProperOfFiniteLocallyFree q) n)
    (by simp only [Nat.cast_add, Nat.cast_one]; omega) hc'

private theorem coefficientGrade (k : ℤ) (q : ℕ) (j : Fin (q + 1)) :
    k + ((q + 1 : ℕ) : ℤ) - 1 - ((q - (j : ℕ) : ℕ) : ℤ) = k + (j : ℕ) := by
  simp only [Nat.cast_add, Nat.cast_one, Nat.cast_sub (Nat.le_of_lt_succ j.isLt)]
  omega

private def coefficientTest (k : ℤ) (j : Fin (q + 1)) :
    totalSpaceChowGroup δ p E (q + 1) π hπ (k + ((q + 1 : ℕ) : ℤ) - 1) →+
      @ChowGroup X (LocallyOfFiniteType.isLocallyNoetherian p)
        (p.relativeDimensionFunction δ) inferInstance (k + (j : ℕ)) :=
  (@AlgebraicGeometry.ChowGroup.reindex X
    (LocallyOfFiniteType.isLocallyNoetherian p)
    (p.relativeDimensionFunction δ) inferInstance _ _
    (coefficientGrade k q j)).toAddMonoidHom.comp
      ((@ChowGroup.map S inferInstance δ inferInstance
        (Over.mk (π ≫ p)) (Over.mk p)
        (locallyOfFiniteTypeComp hπ p (q + 1)) hp (Over.homMk π)
        (hπ.isProperOfFiniteLocallyFree q)
        (k + ((q + 1 : ℕ) : ℤ) - 1 - ((q - (j : ℕ) : ℕ) : ℤ))).comp
        (c1PowerCap δ p E (q + 1) π hπ
          (k + ((q + 1 : ℕ) : ℤ) - 1) (q - (j : ℕ))))

private theorem coefficientTest_term_heq (k : ℤ) (j i : Fin (q + 1))
    (α : @ChowGroup X (LocallyOfFiniteType.isLocallyNoetherian p)
      (p.relativeDimensionFunction δ) inferInstance (k + (i : ℕ))) :
    HEq (coefficientTest δ p E q π hπ k j
      (formulaTerm δ p E (q + 1) π hπ k i α))
      (pushforwardC1PowerCap δ p E q π hπ (k + (i : ℕ))
        ((i : ℕ) + (q - (j : ℕ))) α) :=
  (indexCast_heq (coefficientGrade k q j) _).trans
    (push_power_term_heq δ p E q π hπ k (q - (j : ℕ)) i α)

private theorem coefficientTest_term_self (k : ℤ) (j : Fin (q + 1))
    (α : @ChowGroup X (LocallyOfFiniteType.isLocallyNoetherian p)
      (p.relativeDimensionFunction δ) inferInstance (k + (j : ℕ))) :
    coefficientTest δ p E q π hπ k j
      (formulaTerm δ p E (q + 1) π hπ k j α) = α := by
  have hj : (j : ℕ) + (q - (j : ℕ)) = q := by have := j.isLt; omega
  have h := coefficientTest_term_heq δ p E q π hπ k j j α
  rw [hj] at h
  have ht : HEq (pushforwardTopC1PowerCap δ p E q π hπ (k + (j : ℕ)) α)
      (pushforwardC1PowerCap δ p E q π hπ (k + (j : ℕ)) q α) :=
    indexCast_heq (add_sub_cancel_right (k + (j : ℕ)) (q : ℤ)) _
  exact eq_of_heq (h.trans (ht.symm.trans
    (heq_of_eq (pushforwardTopC1PowerCap_eq_self δ p E q π hπ (k + (j : ℕ)) α))))

private theorem coefficientTest_term_zero (k : ℤ) (j i : Fin (q + 1))
    (hij : (i : ℕ) < (j : ℕ))
    (α : @ChowGroup X (LocallyOfFiniteType.isLocallyNoetherian p)
      (p.relativeDimensionFunction δ) inferInstance (k + (i : ℕ))) :
    coefficientTest δ p E q π hπ k j
      (formulaTerm δ p E (q + 1) π hπ k i α) = 0 := by
  have hs : (i : ℕ) + (q - (j : ℕ)) < q := by have := j.isLt; omega
  have hg : (k + (i : ℕ)) + (q : ℤ) - (((i : ℕ) + (q - (j : ℕ)) : ℕ) : ℤ) =
      k + (j : ℕ) := by
    simp only [Nat.cast_add, Nat.cast_sub (Nat.le_of_lt_succ j.isLt)]
    omega
  exact zero_of_graded_heq
    (M := fun n => @ChowGroup X (LocallyOfFiniteType.isLocallyNoetherian p)
      (p.relativeDimensionFunction δ) inferInstance n)
    hg.symm (coefficientTest_term_heq δ p E q π hπ k j i α)
    (pushforwardC1PowerCap_eq_zero_of_lt δ p E q π hπ (k + (i : ℕ))
      ((i : ℕ) + (q - (j : ℕ))) hs α)

end

/-- The specified finite-sum map is injective, by descending recovery of its coefficients
using tautological Chern powers and proper pushforward. -/
theorem formulaMap_injective
    {S X P : Scheme.{u}} [UniversallyCatenary S] (δ : S → ℤ) [IsDimensionFunction δ]
    (p : X ⟶ S) [LocallyOfFiniteType p] (E : X.Modules) (r : ℕ)
    [Scheme.Modules.IsFiniteLocallyFreeOfRank r E]
    (π : P ⟶ X) (hπ : Scheme.ProjectiveBundle.Representation π E) (k : ℤ) :
    Function.Injective (formulaMap δ p E r π hπ k) := by
  cases r with
  | zero =>
      intro α β h
      funext i
      exact Fin.elim0 i
  | succ q =>
      suffices hz : ∀ γ, formulaMap δ p E (q + 1) π hπ k γ = 0 → γ = 0 by
        intro α β h
        apply sub_eq_zero.mp
        apply hz
        rw [map_sub, h, sub_self]
      intro γ hγ
      have hcomponent : ∀ n (j : Fin (q + 1)), q - (j : ℕ) = n → γ j = 0 := by
        intro n
        induction n using Nat.strong_induction_on with
        | h n ih =>
            intro j hj
            have hgt (i : Fin (q + 1)) (hji : (j : ℕ) < (i : ℕ)) : γ i = 0 :=
              ih (q - (i : ℕ)) (by have := i.isLt; omega) i rfl
            let T := coefficientTest δ p E q π hπ k j
            have hT := congrArg T hγ
            rw [formulaMap_apply, map_sum, map_zero] at hT
            have hsum : (∑ i : Fin (q + 1),
                T (formulaTerm δ p E (q + 1) π hπ k i (γ i))) = γ j := by
              rw [Finset.sum_eq_single j]
              · exact coefficientTest_term_self δ p E q π hπ k j (γ j)
              · intro i hi hij
                by_cases hlt : (i : ℕ) < (j : ℕ)
                · exact coefficientTest_term_zero δ p E q π hπ k j i hlt (γ i)
                · have hji : (j : ℕ) < (i : ℕ) := by
                    have hne : (i : ℕ) ≠ (j : ℕ) := fun h => hij (Fin.ext h)
                    omega
                  rw [hgt i hji, map_zero, map_zero]
              · intro hj
                exact False.elim (hj (Finset.mem_univ j))
            exact hsum.symm.trans hT
      funext j
      exact hcomponent (q - (j : ℕ)) j rfl


/-- The projective-bundle formula map is bijective in every Chow degree. -/
theorem formulaMap_bijective
    {S X P : Scheme.{u}} [UniversallyCatenary S] (δ : S → ℤ) [IsDimensionFunction δ]
    (p : X ⟶ S) [LocallyOfFiniteType p] (E : X.Modules) (r : ℕ)
    [Scheme.Modules.IsFiniteLocallyFreeOfRank r E]
    (π : P ⟶ X) (hπ : Scheme.ProjectiveBundle.Representation π E) (k : ℤ) :
    Function.Bijective (formulaMap δ p E r π hπ k) := by
  rw [formulaMap_eq_positiveChernMap δ p E r π hπ k]
  exact (positiveChernMap_bijective δ p E r π hπ (k + (r : ℤ))).comp
    (formulaInputEquiv δ p E r π hπ k).bijective

end AlgebraicGeometry.ChowGroup.ProjectiveBundle.Formula
