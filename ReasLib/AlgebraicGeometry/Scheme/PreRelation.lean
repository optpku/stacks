module

public import Mathlib.AlgebraicGeometry.Pullbacks
public import Mathlib.CategoryTheory.EquivalenceRelation
public import Mathlib.CategoryTheory.Limits.Constructions.Over.Basic
public import Mathlib.CategoryTheory.Subobject.MonoOver

/-!
# Relations on a scheme over a base

This module records pre-relations and relations in the slice category of schemes over a base.
-/

@[expose] public section

open CategoryTheory Limits

noncomputable section

universe u

namespace AlgebraicGeometry.Scheme

/-- A pre-relation on `U` over `S` is an object over `U ⨯ U` in `Over S`. -/
abbrev PreRelation {S : Scheme.{u}} (U : Over S) := Over (U ⨯ U)

namespace PreRelation

/-- Construct a pre-relation from its source object and its map to `U ⨯ U`. -/
def ofHom {S : Scheme.{u}} {U R : Over S} (j : R ⟶ U ⨯ U) : PreRelation U :=
  Over.mk j

/-- The structure morphism of the pre-relation constructed from `j` is `j`. -/
theorem ofHom_hom {S : Scheme.{u}} {U R : Over S} (j : R ⟶ U ⨯ U) :
    (ofHom j).hom = j := rfl

/-- The first projection of a pre-relation. -/
def t {S : Scheme.{u}} {U : Over S} (P : PreRelation U) : P.left ⟶ U :=
  P.hom ≫ prod.fst

/-- The second projection of a pre-relation. -/
def s {S : Scheme.{u}} {U : Over S} (P : PreRelation U) : P.left ⟶ U :=
  P.hom ≫ prod.snd

/-- The map defining a pre-relation is the product lift of its two projections. -/
theorem hom_eq_prod_lift {S : Scheme.{u}} {U : Over S} (P : PreRelation U) :
    P.hom = prod.lift P.t P.s := by
  exact (prod.hom_ext (prod.lift_fst P.t P.s) (prod.lift_snd P.t P.s)).symm

/-- The map on `T/S`-valued points induced by the two projections of a pre-relation. -/
def pointMap {S : Scheme.{u}} {U : Over S} (P : PreRelation U) (T : Over S) :
    (T ⟶ P.left) → (T ⟶ U) × (T ⟶ U) :=
  fun r ↦ (r ≫ P.t, r ≫ P.s)

/-- The point map sends `r` to its composites with the two projections. -/
theorem pointMap_apply {S : Scheme.{u}} {U : Over S} (P : PreRelation U)
    (T : Over S) (r : T ⟶ P.left) :
    P.pointMap T r = (r ≫ P.t, r ≫ P.s) := rfl

/-- The image relation on the `T/S`-valued points of `U`. -/
def pointRel {S : Scheme.{u}} {U : Over S} (P : PreRelation U) (T : Over S) :
    (T ⟶ U) → (T ⟶ U) → Prop :=
  fun x y ↦ ∃ r : T ⟶ P.left, r ≫ P.t = x ∧ r ≫ P.s = y

/-- Two `T/S`-valued points are related exactly when they lift to a point of the source. -/
theorem pointRel_iff {S : Scheme.{u}} {U : Over S} (P : PreRelation U)
    (T : Over S) (x y : T ⟶ U) :
    P.pointRel T x y ↔ ∃ r : T ⟶ P.left, r ≫ P.t = x ∧ r ≫ P.s = y := Iff.rfl

/-- A pre-relation is a pre-equivalence relation when every induced point relation is an
equivalence relation. -/
def IsPreEquivalence {S : Scheme.{u}} {U : Over S} (P : PreRelation U) : Prop :=
  ∀ T : Over S, Equivalence (P.pointRel T)

/-- The pointwise characterization of a pre-equivalence relation. -/
theorem isPreEquivalence_iff {S : Scheme.{u}} {U : Over S} (P : PreRelation U) :
    P.IsPreEquivalence ↔ ∀ T : Over S, Equivalence (P.pointRel T) := Iff.rfl

end PreRelation

/-- A relation on `U` over `S` is a monomorphism into `U ⨯ U` in `Over S`. -/
abbrev Relation {S : Scheme.{u}} (U : Over S) := MonoOver (U ⨯ U)

namespace Relation

/-- Forget the monomorphism property of a relation. -/
def toPreRelation {S : Scheme.{u}} {U : Over S} (Q : Relation U) : PreRelation U :=
  Q.obj

/-- Forgetting a relation preserves its defining arrow. -/
theorem toPreRelation_hom {S : Scheme.{u}} {U : Over S} (Q : Relation U) :
    Q.toPreRelation.hom = Q.arrow := rfl

/-- Regard a pre-relation with monic defining arrow as a relation. -/
def ofPreRelation {S : Scheme.{u}} {U : Over S} (P : PreRelation U)
    [Mono P.hom] : Relation U :=
  MonoOver.mk P.hom

/-- The relation obtained from a monic pre-relation has the same defining arrow. -/
theorem ofPreRelation_arrow {S : Scheme.{u}} {U : Over S} (P : PreRelation U)
    [Mono P.hom] :
    (ofPreRelation P).arrow = P.hom := rfl

end Relation

namespace PreRelation

/-- A monic defining map makes the two projections of a pre-relation jointly monic. -/
instance instJointlyMono₂ {S : Scheme.{u}} {U : Over S} (P : PreRelation U)
    [Mono P.hom] : JointlyMono₂ P.t P.s := by
  constructor
  intro T f g ht hs
  apply (cancel_mono P.hom).1
  apply prod.hom_ext
  · simpa only [t, Category.assoc] using ht
  · simpa only [s, Category.assoc] using hs

/-- An internal equivalence relation has a monic defining map to `U ⨯ U`. -/
instance instMonoHom {S : Scheme.{u}} {U : Over S} (P : PreRelation U)
    [IsEquivalenceRelation P.t P.s] : Mono P.hom := by
  obtain ⟨e⟩ := IsEquivalenceRelation.nonempty_equivalenceRelation (p₁ := P.t) (p₂ := P.s)
  constructor
  intro T f g h
  exact e.right_cancellation f g
    (by simpa only [t, Category.assoc] using congrArg (fun k ↦ k ≫ prod.fst) h)
    (by simpa only [s, Category.assoc] using congrArg (fun k ↦ k ≫ prod.snd) h)

/-- Internal equivalence is equivalent to being both a relation and a pre-equivalence relation. -/
theorem isEquivalenceRelation_iff {S : Scheme.{u}} {U : Over S} (P : PreRelation U) :
    IsEquivalenceRelation P.t P.s ↔ Mono P.hom ∧ P.IsPreEquivalence := by
  constructor
  · intro h
    letI := h
    refine ⟨inferInstance, ?_⟩
    obtain ⟨e⟩ := IsEquivalenceRelation.nonempty_equivalenceRelation (p₁ := P.t) (p₂ := P.s)
    intro T
    refine ⟨?_, ?_, ?_⟩
    · intro x
      exact ⟨x ≫ e.r, by simp, by simp⟩
    · rintro x y ⟨r, hx, hy⟩
      exact ⟨r ≫ e.s, by simpa only [Category.assoc, e.symmetry₁] using hy,
        by simpa only [Category.assoc, e.symmetry₂] using hx⟩
    · rintro x y z ⟨r, hx, hy⟩ ⟨r', hy', hz⟩
      let l := PullbackCone.IsLimit.lift e.isLimit r r' (hy.trans hy'.symm)
      exact ⟨l ≫ e.t,
        by simpa only [Category.assoc, e.transitivity₁, l,
          PullbackCone.IsLimit.lift_fst_assoc] using hx,
        by simpa only [Category.assoc, e.transitivity₂, l,
          PullbackCone.IsLimit.lift_snd_assoc] using hz⟩
  · rintro ⟨hm, hP⟩
    letI := hm
    obtain ⟨r, hr₁, hr₂⟩ := (hP U).refl (𝟙 U)
    have hi : P.pointRel P.left P.s P.t :=
      (hP P.left).symm ⟨𝟙 _, by simp, by simp⟩
    obtain ⟨i, hi₁, hi₂⟩ := hi
    have hc₁ : P.pointRel (pullback P.s P.t)
        (pullback.fst P.s P.t ≫ P.t) (pullback.fst P.s P.t ≫ P.s) :=
      ⟨pullback.fst _ _, rfl, rfl⟩
    have hc₂ : P.pointRel (pullback P.s P.t)
        (pullback.fst P.s P.t ≫ P.s) (pullback.snd P.s P.t ≫ P.s) :=
      ⟨pullback.snd _ _, pullback.condition.symm, rfl⟩
    obtain ⟨c, hc₁, hc₂⟩ := (hP _).trans hc₁ hc₂
    exact ⟨⟨{
      right_cancellation := JointlyMono₂.right_cancellation
      r := r
      reflexivity₁ := hr₁
      reflexivity₂ := hr₂
      s := i
      symmetry₁ := hi₁
      symmetry₂ := hi₂
      c := pullback.cone P.s P.t
      isLimit := pullback.isLimit P.s P.t
      t := c
      transitivity₁ := hc₁
      transitivity₂ := hc₂ }⟩⟩

/-- Internal equivalence is characterized on every scheme of points over the base by injectivity
of the point map and the equivalence-relation property of its image. -/
theorem isEquivalenceRelation_iff_points {S : Scheme.{u}} {U : Over S}
    (P : PreRelation U) :
    IsEquivalenceRelation P.t P.s ↔
      ∀ T : Over S, Function.Injective (P.pointMap T) ∧ Equivalence (P.pointRel T) := by
  rw [isEquivalenceRelation_iff]
  constructor
  · rintro ⟨hm, hP⟩ T
    letI := hm
    refine ⟨?_, hP T⟩
    intro f g h
    exact JointlyMono₂.right_cancellation f g
      (congrArg Prod.fst h) (congrArg Prod.snd h)
  · intro h
    refine ⟨?_, fun T ↦ (h T).2⟩
    constructor
    intro T f g hfg
    apply (h T).1
    apply Prod.ext
    · simpa only [pointMap, t, Category.assoc] using
        congrArg (fun k ↦ k ≫ prod.fst) hfg
    · simpa only [pointMap, s, Category.assoc] using
        congrArg (fun k ↦ k ≫ prod.snd) hfg

end PreRelation

end AlgebraicGeometry.Scheme
