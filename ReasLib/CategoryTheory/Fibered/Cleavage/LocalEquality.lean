module

public import Mathlib.CategoryTheory.Quotient.LocallySmall
public import Mathlib.CategoryTheory.Sites.Grothendieck
public import ReasLib.CategoryTheory.Fibered.Cleavage.ReindexIso

/-!
# Local equality relative to a cleavage

This module owns the site-local relation on morphisms of a category fibred over
a site.  The quotient category itself is mathlib's `CategoryTheory.Quotient`:
the local construction supplies a `HomRel`, proves it is a `Congruence`, and
then uses the canonical quotient functor and its universal factorization API.
Mathlib's quotient-local-smallness instance is re-exported, so size-sensitive
consumers do not need to rebuild smallness separately for this quotient.
-/

@[expose] public section

universe u v uS vS

namespace CategoryTheory

variable {C : Type u} [Category.{v} C]
variable {S : Type uS} [Category.{vS} S]
variable {p : S ⥤ C}

namespace Functor.Cleavage

namespace LocalEquality

/-- Equality after restriction is closed under a further base restriction. -/
theorem equalRestrictionSieve_downward_closed (χ : p.Cleavage) {x y : S} (f g : x ⟶ y)
    {Y Z : C} {q : Y ⟶ p.obj x}
    (hq :
      χ.cartesianHom q (Functor.Fiber.mk (p := p) (a := x) rfl) ≫ f =
        χ.cartesianHom q (Functor.Fiber.mk (p := p) (a := x) rfl) ≫ g)
    (r : Z ⟶ Y) :
    χ.cartesianHom (r ≫ q) (Functor.Fiber.mk (p := p) (a := x) rfl) ≫ f =
      χ.cartesianHom (r ≫ q) (Functor.Fiber.mk (p := p) (a := x) rfl) ≫ g := by
  letI : p.IsStronglyCartesian q
      (χ.cartesianHom q (Functor.Fiber.mk (p := p) (a := x) rfl)) :=
    cartesianHom.isStronglyCartesian χ q _
  letI : p.IsStronglyCartesian (r ≫ q)
      (χ.cartesianHom (r ≫ q) (Functor.Fiber.mk (p := p) (a := x) rfl)) :=
    cartesianHom.isStronglyCartesian χ (r ≫ q) _
  have hfac := IsStronglyCartesian.fac p q
    (χ.cartesianHom q (Functor.Fiber.mk (p := p) (a := x) rfl))
    (g := r) (f' := r ≫ q) rfl
    (χ.cartesianHom (r ≫ q) (Functor.Fiber.mk (p := p) (a := x) rfl))
  rw [← hfac, Category.assoc, Category.assoc, hq]

/-- The sieve of base arrows along which two morphisms become equal after cartesian restriction
for a specified cleavage. -/
def equalRestrictionSieve (χ : p.Cleavage) {x y : S} (f g : x ⟶ y) : Sieve (p.obj x) where
  arrows _ q :=
    χ.cartesianHom q (Functor.Fiber.mk (p := p) (a := x) rfl) ≫ f =
      χ.cartesianHom q (Functor.Fiber.mk (p := p) (a := x) rfl) ≫ g
  downward_closed := fun hq r => equalRestrictionSieve_downward_closed χ f g hq r

/-- Two total-category morphisms are locally equal relative to a cleavage when they have the
same base map and their strict-equality restriction sieve is covering. -/
def locallyEqual (J : GrothendieckTopology C) (χ : p.Cleavage)
    {x y : S} (f g : x ⟶ y) : Prop :=
  p.map f = p.map g ∧ equalRestrictionSieve χ f g ∈ J (p.obj x)

/-- The sieve formulation of local equality.  This is the canonical site-theoretic definition. -/
theorem locallyEqual_iff_equalRestrictionSieve_mem
    (J : GrothendieckTopology C) (χ : p.Cleavage) {x y : S} (f g : x ⟶ y) :
    locallyEqual J χ f g ↔
      p.map f = p.map g ∧ equalRestrictionSieve χ f g ∈ J (p.obj x) := Iff.rfl

/-- The covering-family form of local equality used in the source construction. -/
theorem locallyEqual_iff_exists_cover
    (J : GrothendieckTopology C) (χ : p.Cleavage) {x y : S} (f g : x ⟶ y) :
    locallyEqual J χ f g ↔
      p.map f = p.map g ∧
        ∃ R : J.Cover (p.obj x), ∀ I : R.Arrow,
          χ.cartesianHom I.f (Functor.Fiber.mk (p := p) (a := x) rfl) ≫ f =
            χ.cartesianHom I.f (Functor.Fiber.mk (p := p) (a := x) rfl) ≫ g := by
  constructor
  · rintro ⟨hbase, hcover⟩
    refine ⟨hbase, ⟨equalRestrictionSieve χ f g, hcover⟩, ?_⟩
    intro I
    exact I.hf
  · rintro ⟨hbase, R, hR⟩
    refine ⟨hbase, J.superset_covering ?_ R.condition⟩
    intro Z q hq
    exact hR ⟨Z, q, hq⟩

set_option backward.isDefEq.respectTransparency false in
/-- Equality after a strongly cartesian lift implies equality after the chosen lift. -/
theorem equalRestrictionSieve_of_stronglyCartesian
    (χ : p.Cleavage) {x y a : S} (f g : x ⟶ y)
    {U : C} (q : U ⟶ p.obj x) (φ : a ⟶ x)
    (hφ : p.IsStronglyCartesian q φ) (h : φ ≫ f = φ ≫ g) :
    equalRestrictionSieve χ f g q := by
  letI := hφ
  letI : p.IsStronglyCartesian q
      (χ.cartesianHom q (Functor.Fiber.mk (p := p) (a := x) rfl)) :=
    cartesianHom.isStronglyCartesian χ q _
  have hfac := IsCartesian.fac p q φ
    (χ.cartesianHom q (Functor.Fiber.mk (p := p) (a := x) rfl))
  change _ ≫ f = _ ≫ g
  rw [← hfac, Category.assoc, Category.assoc, h]

/-- Local equality is independent of the selected cleavage.  The cleavage-explicit relation is
used to keep its construction concrete, while this theorem exposes its intrinsic meaning. -/
theorem locallyEqual_iff_of_cleavage
    (J : GrothendieckTopology C) (χ₁ χ₂ : p.Cleavage) {x y : S} (f g : x ⟶ y) :
    locallyEqual J χ₁ f g ↔ locallyEqual J χ₂ f g := by
  have transfer (χ χ' : p.Cleavage) (h : locallyEqual J χ f g) :
      locallyEqual J χ' f g := by
    refine ⟨h.1, J.superset_covering ?_ h.2⟩
    intro U q hq
    exact equalRestrictionSieve_of_stronglyCartesian χ' f g q
      (χ.cartesianHom q (Functor.Fiber.mk (p := p) (a := x) rfl))
      (cartesianHom.isStronglyCartesian χ q _) hq
  exact ⟨transfer χ₁ χ₂, transfer χ₂ χ₁⟩

/-- Local equality relative to a cleavage is reflexive. -/
theorem locallyEqual_refl (J : GrothendieckTopology C) (χ : p.Cleavage)
    {x y : S} (f : x ⟶ y) :
    locallyEqual J χ f f := by
  refine ⟨rfl, J.superset_covering ?_ (J.top_mem _)⟩
  intro Z q hq
  rfl

/-- Local equality relative to a cleavage is symmetric. -/
theorem locallyEqual_symm (J : GrothendieckTopology C) (χ : p.Cleavage)
    {x y : S} {f g : x ⟶ y} (h : locallyEqual J χ f g) :
    locallyEqual J χ g f := by
  refine ⟨h.1.symm, ?_⟩
  apply J.superset_covering ?_ h.2
  intro Z q hq
  change _ = _ at hq ⊢
  exact hq.symm

/-- Local equality relative to a cleavage is transitive. -/
theorem locallyEqual_trans (J : GrothendieckTopology C) (χ : p.Cleavage)
    {x y : S} {f g h : x ⟶ y}
    (hfg : locallyEqual J χ f g) (hgh : locallyEqual J χ g h) :
    locallyEqual J χ f h := by
  refine ⟨hfg.1.trans hgh.1, J.superset_covering ?_ (J.intersection_covering hfg.2 hgh.2)⟩
  intro Z q hq
  change _ ∧ _ at hq
  exact hq.1.trans hq.2

/-- Local equality is stable under postcomposition. -/
theorem locallyEqual_comp_right (J : GrothendieckTopology C) (χ : p.Cleavage)
    {x y z : S} {f g : x ⟶ y} (h : locallyEqual J χ f g) (a : y ⟶ z) :
    locallyEqual J χ (f ≫ a) (g ≫ a) := by
  refine ⟨by simpa using congrArg (fun k => k ≫ p.map a) h.1, ?_⟩
  apply J.superset_covering ?_ h.2
  intro Z q hq
  change _ ≫ (f ≫ a) = _ ≫ (g ≫ a)
  change _ ≫ f = _ ≫ g at hq
  simpa only [Category.assoc] using congrArg (fun k => k ≫ a) hq

set_option backward.isDefEq.respectTransparency false in
/-- Local equality is stable under precomposition. -/
theorem locallyEqual_comp_left (J : GrothendieckTopology C) (χ : p.Cleavage)
    {w x y : S} (a : w ⟶ x) {f g : x ⟶ y} (h : locallyEqual J χ f g) :
    locallyEqual J χ (a ≫ f) (a ≫ g) := by
  refine ⟨by simpa using congrArg (fun k => p.map a ≫ k) h.1,
    J.superset_covering ?_ (J.pullback_stable (p.map a) h.2)⟩
  intro U q hq
  let t := χ.cartesianHom q (Functor.Fiber.mk (p := p) (a := w) rfl)
  let u := χ.cartesianHom (q ≫ p.map a) (Functor.Fiber.mk (p := p) (a := x) rfl)
  letI : p.IsStronglyCartesian q t := cartesianHom.isStronglyCartesian χ q _
  letI : p.IsStronglyCartesian (q ≫ p.map a) u :=
    cartesianHom.isStronglyCartesian χ (q ≫ p.map a) _
  have hfac := IsCartesian.fac p (q ≫ p.map a) u (t ≫ a)
  change u ≫ f = u ≫ g at hq
  change t ≫ (a ≫ f) = t ≫ (a ≫ g)
  rw [← Category.assoc, ← Category.assoc, ← hfac, Category.assoc, Category.assoc, hq]

/-- Local equality is stable under simultaneous pre- and postcomposition. -/
theorem locallyEqual_comp (J : GrothendieckTopology C) (χ : p.Cleavage)
    {w x y z : S} (a : w ⟶ x) {f g : x ⟶ y}
    (h : locallyEqual J χ f g) (b : y ⟶ z) :
    locallyEqual J χ ((a ≫ f) ≫ b) ((a ≫ g) ≫ b) := by
  exact locallyEqual_comp_right J χ (locallyEqual_comp_left J χ a h) b

set_option backward.isDefEq.respectTransparency false in
/-- Local equality can be cancelled after postcomposition with a strongly cartesian morphism
when the two candidate morphisms have the same base map. -/
theorem locallyEqual.of_comp_right_stronglyCartesian
    (J : GrothendieckTopology C) (χ : p.Cleavage)
    {U V : C} {q : U ⟶ V} {z x y : S} {φ : x ⟶ y}
    (hφ : p.IsStronglyCartesian q φ) {f g : z ⟶ x}
    (hbase : p.map f = p.map g)
    (hcomp : locallyEqual J χ (f ≫ φ) (g ≫ φ)) :
    locallyEqual J χ f g := by
  letI := hφ
  subst_hom_lift p q φ
  refine ⟨hbase, J.superset_covering ?_ hcomp.2⟩
  intro W r hr
  let t := χ.cartesianHom r (Functor.Fiber.mk (p := p) (a := z) rfl)
  have hmap : p.map (t ≫ f) = p.map (t ≫ g) := by
    simp only [p.map_comp, hbase]
  letI : p.IsHomLift (p.map (t ≫ f)) (t ≫ g) := by
    rw [hmap]
    infer_instance
  apply IsStronglyCartesian.ext p (p.map φ) φ (p.map (t ≫ f))
  exact (Category.assoc t f φ).trans (hr.trans (Category.assoc t g φ).symm)

set_option backward.isDefEq.respectTransparency false in
/-- Local equality after a strongly cartesian arrow covers its base arrow. -/
theorem equalRestrictionSieve_pullback_mem
    (J : GrothendieckTopology C) (χ : p.Cleavage) {x y a : S} (f g : x ⟶ y)
    {U V : C} (q : U ⟶ V) (φ : a ⟶ x)
    (hφ : p.IsStronglyCartesian q φ) (h : locallyEqual J χ (φ ≫ f) (φ ≫ g)) :
    (equalRestrictionSieve χ f g).pullback (p.map φ) ∈ J (p.obj a) := by
  letI := hφ
  subst_hom_lift p q φ
  apply J.superset_covering ?_ h.2
  intro W r hr
  let t := χ.cartesianHom r (Functor.Fiber.mk (p := p) (a := _) rfl)
  letI : p.IsStronglyCartesian r t := cartesianHom.isStronglyCartesian χ r _
  apply equalRestrictionSieve_of_stronglyCartesian χ f g (r ≫ p.map φ) (t ≫ φ)
    (inferInstance)
  exact (Category.assoc t φ f).trans (hr.trans (Category.assoc t φ g).symm)

/-- The Hom relation for the local-equality quotient category. -/
def homRel (J : GrothendieckTopology C) (χ : p.Cleavage) : HomRel S :=
  fun _ _ f g => locallyEqual J χ f g

/-- The local-equality Hom relation is exactly the local-equality predicate on each Hom set. -/
@[simp]
theorem homRel_iff (J : GrothendieckTopology C) (χ : p.Cleavage)
    {x y : S} (f g : x ⟶ y) :
    homRel J χ f g ↔ locallyEqual J χ f g := Iff.rfl

/-- The local-equality Hom relation is a congruence, so mathlib's quotient category identifies
exactly locally equal representatives rather than taking a larger compositional closure. -/
instance homRelCongruence (J : GrothendieckTopology C) (χ : p.Cleavage) :
    Congruence (homRel J χ) where
  comp_left := by
    intro X Y Z a f g h
    exact locallyEqual_comp_left J χ a h
  comp_right := by
    intro X Y Z f g a h
    exact locallyEqual_comp_right J χ h a
  equivalence :=
    { refl := locallyEqual_refl J χ
      symm := locallyEqual_symm J χ
      trans := locallyEqual_trans J χ }

/-- The category obtained by quotienting total-category morphisms by local equality.  This is
the canonical `CategoryTheory.Quotient` of `homRel`. -/
abbrev QuotientTotal (J : GrothendieckTopology C) (χ : p.Cleavage) :=
  CategoryTheory.Quotient (homRel J χ)

namespace QuotientTotal

/-- The object type of the local-equality quotient is canonically equivalent to the object type
of the original total category. The quotient changes morphisms, not objects. -/
def objectEquiv (J : GrothendieckTopology C) (χ : p.Cleavage) :
    QuotientTotal J χ ≃ S :=
  CategoryTheory.Quotient.equiv (homRel J χ)

/-- The quotient object represented by an original total-category object. -/
abbrev ofObj (J : GrothendieckTopology C) (χ : p.Cleavage) (x : S) : QuotientTotal J χ :=
  (CategoryTheory.Quotient.functor (homRel J χ)).obj x

/-- The local-equality class of a total-category morphism. -/
abbrev homMk (J : GrothendieckTopology C) (χ : p.Cleavage)
    {x y : S} (f : x ⟶ y) : ofObj J χ x ⟶ ofObj J χ y :=
  (CategoryTheory.Quotient.functor (homRel J χ)).map f

/-- Equality of local-equality quotient representatives is equivalent to local equality. -/
theorem homMk_eq_iff_locallyEqual (J : GrothendieckTopology C) (χ : p.Cleavage)
    {x y : S} {f g : x ⟶ y} :
    homMk J χ f = homMk J χ g ↔ locallyEqual J χ f g := by
  apply Quotient.functor_map_eq_iff

/-- Equality of local-equality quotient representatives is equivalently equality of base maps
and coverage of the strict-equality restriction sieve. -/
theorem homMk_eq_iff_equalRestrictionSieve_mem
    (J : GrothendieckTopology C) (χ : p.Cleavage) {x y : S} {f g : x ⟶ y} :
    homMk J χ f = homMk J χ g ↔
      p.map f = p.map g ∧ equalRestrictionSieve χ f g ∈ J (p.obj x) := by
  rw [homMk_eq_iff_locallyEqual, locallyEqual_iff_equalRestrictionSieve_mem]

/-- A covering strict-equality restriction sieve identifies two local-equality quotient
representatives. -/
theorem homMk_eq_of_equalRestrictionSieve_mem
    (J : GrothendieckTopology C) (χ : p.Cleavage) {x y : S} {f g : x ⟶ y}
    (hbase : p.map f = p.map g)
    (hcover : equalRestrictionSieve χ f g ∈ J (p.obj x)) :
    homMk J χ f = homMk J χ g :=
  (homMk_eq_iff_equalRestrictionSieve_mem J χ).2 ⟨hbase, hcover⟩

set_option backward.isDefEq.respectTransparency false in
/-- Quotient representatives agree when their cartesian restrictions agree over a covering
family. -/
theorem homMk_eq_of_cover_eq (J : GrothendieckTopology C) (χ : p.Cleavage)
    {x y : S} {f g : x ⟶ y}
    (hbase : p.map f = p.map g)
    (R : J.Cover (p.obj x))
    (hR : ∀ I : R.Arrow,
      homMk J χ
          (χ.cartesianHom I.f (Functor.Fiber.mk (p := p) (a := x) rfl) ≫ f) =
        homMk J χ
          (χ.cartesianHom I.f (Functor.Fiber.mk (p := p) (a := x) rfl) ≫ g)) :
    homMk J χ f = homMk J χ g := by
  apply (homMk_eq_iff_locallyEqual J χ).2
  refine ⟨hbase, J.transitive R.condition _ ?_⟩
  intro U q hq
  let t := χ.cartesianHom q (Functor.Fiber.mk (p := p) (a := x) rfl)
  letI : p.IsStronglyCartesian q t := cartesianHom.isStronglyCartesian χ q _
  have ht := equalRestrictionSieve_pullback_mem J χ f g q t inferInstance
    ((homMk_eq_iff_locallyEqual J χ).1 (hR ⟨U, q, hq⟩))
  have hqmap : q = eqToHom (IsHomLift.domain_eq p q t).symm ≫ p.map t := by
    simpa using IsHomLift.fac p q t
  simpa only [← Sieve.pullback_comp, ← hqmap] using
    J.pullback_stable (eqToHom (IsHomLift.domain_eq p q t).symm) ht

/-- Local equality follows when quotient representatives agree after cartesian restriction over
a covering family. -/
theorem locallyEqual_of_cover_eq (J : GrothendieckTopology C) (χ : p.Cleavage)
    {x y : S} {f g : x ⟶ y}
    (hbase : p.map f = p.map g)
    (R : J.Cover (p.obj x))
    (hR : ∀ I : R.Arrow,
      homMk J χ
          (χ.cartesianHom I.f (Functor.Fiber.mk (p := p) (a := x) rfl) ≫ f) =
        homMk J χ
          (χ.cartesianHom I.f (Functor.Fiber.mk (p := p) (a := x) rfl) ≫ g)) :
    locallyEqual J χ f g := by
  exact (homMk_eq_iff_locallyEqual J χ).1 (homMk_eq_of_cover_eq J χ hbase R hR)

/-- The canonical projection from the local-equality quotient category to the base category. -/
def projection (J : GrothendieckTopology C) (χ : p.Cleavage) : QuotientTotal J χ ⥤ C :=
  CategoryTheory.Quotient.lift (homRel J χ) p (fun _ _ _ _ h ↦ h.1)

/-- The quotient projection has the original projection on underlying objects. -/
@[simp]
theorem projection_obj (J : GrothendieckTopology C) (χ : p.Cleavage)
    (x : QuotientTotal J χ) :
    (projection J χ).obj x = p.obj x.as := rfl

/-- The quotient projection sends a representative to its original base map. -/
@[simp]
theorem projection_map_homMk (J : GrothendieckTopology C) (χ : p.Cleavage)
    {x y : S} (f : x ⟶ y) :
    (projection J χ).map (homMk J χ f) = p.map f := rfl

set_option backward.isDefEq.respectTransparency false in
/-- A strongly cartesian representative remains strongly cartesian after passing to its
local-equality class. -/
theorem homMk_isStronglyCartesian (J : GrothendieckTopology C) (χ : p.Cleavage)
    {U V : C} {q : U ⟶ V} {x y : S} (φ : x ⟶ y)
    (hφ : p.IsStronglyCartesian q φ) :
    (projection J χ).IsStronglyCartesian q (homMk J χ φ) := by
  letI := hφ
  subst_hom_lift p q φ
  refine { toIsHomLift := ?_, universal_property' := ?_ }
  · change (projection J χ).IsHomLift ((projection J χ).map (homMk J χ φ))
      (homMk J χ φ)
    infer_instance
  · intro a g ψ hψ
    rcases a with ⟨a⟩
    obtain ⟨ψ, rfl⟩ := (Quotient.functor (homRel J χ)).map_surjective ψ
    have hψmap : g ≫ p.map φ = p.map ψ := by
      simpa only [projection_map_homMk] using
        IsHomLift.eq_of_isHomLift (projection J χ) (g ≫ p.map φ) (homMk J χ ψ)
    letI : p.IsHomLift (g ≫ p.map φ) ψ := by
      rw [hψmap]
      infer_instance
    obtain ⟨τ, ⟨hτ, hfac⟩, _⟩ :=
      IsStronglyCartesian.universal_property' (p := p) (φ := φ) (p.map φ) g ψ
    letI := hτ
    have hτmap : g = p.map τ := IsHomLift.eq_of_isHomLift p g τ
    refine ⟨homMk J χ τ, ⟨?_, ?_⟩, ?_⟩
    · rw [hτmap]
      change (projection J χ).IsHomLift ((projection J χ).map (homMk J χ τ))
        (homMk J χ τ)
      infer_instance
    · simpa only [homMk, Functor.map_comp] using congrArg (homMk J χ) hfac
    · rintro σ ⟨hσ, hσfac⟩
      obtain ⟨σ, rfl⟩ := (Quotient.functor (homRel J χ)).map_surjective σ
      letI := hσ
      have hσmap : g = p.map σ := by
        simpa only [projection_map_homMk] using
          IsHomLift.eq_of_isHomLift (projection J χ) g (homMk J χ σ)
      apply (homMk_eq_iff_locallyEqual J χ).2
      apply locallyEqual.of_comp_right_stronglyCartesian J χ hφ (hσmap.symm.trans hτmap)
      apply (homMk_eq_iff_locallyEqual J χ).1
      calc
        homMk J χ (σ ≫ φ) = homMk J χ σ ≫ homMk J χ φ :=
          (Quotient.functor (homRel J χ)).map_comp σ φ
        _ = homMk J χ ψ := hσfac
        _ = homMk J χ (τ ≫ φ) := congrArg (homMk J χ) hfac.symm

set_option backward.isDefEq.respectTransparency false in
/-- Quotient morphisms are equal when their base maps agree and their precomposites by the
chosen cartesian arrows of a cover are equal. -/
theorem eq_of_cover_comp_homMk_eq (J : GrothendieckTopology C) (χ : p.Cleavage) {x y : S}
    (a b : ofObj J χ x ⟶ ofObj J χ y)
    (hbase : (projection J χ).map a = (projection J χ).map b)
    (R : J.Cover (p.obj x))
    (hR : ∀ I : R.Arrow,
      homMk J χ
          (χ.cartesianHom I.f (Functor.Fiber.mk (p := p) (a := x) rfl)) ≫ a =
        homMk J χ
          (χ.cartesianHom I.f (Functor.Fiber.mk (p := p) (a := x) rfl)) ≫ b) :
    a = b := by
  obtain ⟨a, rfl⟩ := (Quotient.functor (homRel J χ)).map_surjective a
  obtain ⟨b, rfl⟩ := (Quotient.functor (homRel J χ)).map_surjective b
  apply homMk_eq_of_cover_eq J χ hbase R
  intro I
  simpa only [homMk, Functor.map_comp] using hR I

set_option backward.isDefEq.respectTransparency false in
/-- Quotient morphisms are equal when they agree after precomposition by any strongly cartesian
testing family over a cover. -/
theorem eq_of_cover_comp_stronglyCartesian
    (J : GrothendieckTopology C) (χ : p.Cleavage) {x y : S}
    (a b : ofObj J χ x ⟶ ofObj J χ y)
    (hbase : (projection J χ).map a = (projection J χ).map b)
    (R : J.Cover (p.obj x))
    (w : R.Arrow → QuotientTotal J χ)
    (φ : ∀ I : R.Arrow, w I ⟶ ofObj J χ x)
    (hφ : ∀ I : R.Arrow, (projection J χ).IsStronglyCartesian I.f (φ I))
    (hR : ∀ I : R.Arrow, φ I ≫ a = φ I ≫ b) :
    a = b := by
  apply eq_of_cover_comp_homMk_eq J χ a b hbase R
  intro I
  let t := χ.cartesianHom I.f (Functor.Fiber.mk (p := p) (a := x) rfl)
  letI := hφ I
  letI : (projection J χ).IsStronglyCartesian I.f (homMk J χ t) :=
    homMk_isStronglyCartesian J χ t (cartesianHom.isStronglyCartesian χ I.f _)
  have hfac := IsCartesian.fac (projection J χ) I.f (φ I) (homMk J χ t)
  rw [← hfac, Category.assoc, Category.assoc, hR I]

set_option backward.isDefEq.respectTransparency false in
/-- Fiber morphisms of the quotient projection are equal when a covering strongly cartesian
testing family makes their underlying composites equal. -/
theorem fiberHom.eq_of_cover_comp_stronglyCartesian
    (J : GrothendieckTopology C) (χ : p.Cleavage) {U : C}
    {x y : (projection J χ).Fiber U} (a b : x ⟶ y)
    (R : J.Cover U)
    (w : R.Arrow → QuotientTotal J χ)
    (φ : ∀ I : R.Arrow, w I ⟶ x.1)
    (hφ : ∀ I : R.Arrow, (projection J χ).IsStronglyCartesian I.f (φ I))
    (hR : ∀ I : R.Arrow, φ I ≫ a.1 = φ I ≫ b.1) :
    a = b := by
  rcases x with ⟨⟨x⟩, hx⟩
  rcases y with ⟨⟨y⟩, hy⟩
  change p.obj x = U at hx
  cases hx
  apply Functor.Fiber.hom_ext
  apply QuotientTotal.eq_of_cover_comp_stronglyCartesian J χ a.1 b.1 ?_ R w φ hφ hR
  letI := a.2
  letI := b.2
  rw [IsHomLift.fac' (projection J χ) (𝟙 (p.obj x)) a.1,
    IsHomLift.fac' (projection J χ) (𝟙 (p.obj x)) b.1]

set_option backward.isDefEq.respectTransparency false in
/-- The local-equality quotient projection is fibred over the base category. -/
instance projectionIsFibered (J : GrothendieckTopology C) (χ : p.Cleavage) :
    (projection J χ).IsFibered := by
  apply IsFibered.of_exists_isStronglyCartesian
  rintro ⟨a⟩ U q
  exact ⟨ofObj J χ (χ.reindexObj q (Functor.Fiber.mk (p := p) (a := a) rfl)).1,
    homMk J χ (χ.cartesianHom q (Functor.Fiber.mk (p := p) (a := a) rfl)),
    homMk_isStronglyCartesian J χ _ (cartesianHom.isStronglyCartesian χ q _)⟩

/-- The canonical quotient functor from the original total category. -/
abbrev quotientFunctor (J : GrothendieckTopology C) (χ : p.Cleavage) :
    S ⥤ QuotientTotal J χ :=
  CategoryTheory.Quotient.functor (homRel J χ)

/-- The local-equality quotient functor commutes with the projection to the base. -/
theorem quotientFunctor_comp_projection (J : GrothendieckTopology C) (χ : p.Cleavage) :
    quotientFunctor J χ ⋙ projection J χ = p := by
  apply CategoryTheory.Quotient.lift_spec

end QuotientTotal

end LocalEquality

end Functor.Cleavage

end CategoryTheory
