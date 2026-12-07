module

public import ReasLib.AlgebraicGeometry.WeilCohomology.SchemeClassical
public import Mathlib.Algebra.Category.ModuleCat.Basic
public import Mathlib.Algebra.Module.ULift
public import Mathlib.CategoryTheory.GradedObject

/-!
# Evaluation without choosing a presentation

Use compatible families on all arrows from presented schemes. This is the
pointwise right Kan extension model, written as a submodule of a product rather
than using chosen limits. No essential-surjectivity witness is selected.
The target is `GradedObject ℤ (ModuleCat.{max u w x} F)`; in particular we do
not assert that this product is small in the original cohomology universe `x`.
-/

@[expose] public section

noncomputable section

open AlgebraicGeometry CategoryTheory

universe u v w x y z

namespace WeilCohomology.SchemeClassicalTheory

variable {k : Type u} [Field k]
variable {F : Type v} [Field F] [CharZero F]
variable {TateLine : Type w} [AddCommGroup TateLine] [Module F TateLine]
variable {V : Type w} [Category.{z} V]
variable {dimension : V → ℕ} {product : V → V → V}
variable {fst : ∀ X Y, product X Y ⟶ X} {snd : ∀ X Y, product X Y ⟶ Y}
variable {point : V} {H : V → Type x} {CH : V → Type y}
variable [∀ X, Ring (H X)] [∀ X, Algebra F (H X)] [∀ X, CommRing (CH X)]
variable {Hgrade : ∀ X, ℤ → Submodule F (H X)}
variable {CHgrade : ∀ X, ℤ → Submodule ℤ (CH X)}
variable [∀ X, GradedAlgebra (Hgrade X)] [∀ X, GradedAlgebra (CHgrade X)]
variable {cyclePullback : ∀ {X Y : V}, (X ⟶ Y) → CHgrade Y →ₐᵍ[ℤ] CHgrade X}
variable {cyclePushforward : ∀ {X Y : V}, (X ⟶ Y) → CH X →+ CH Y}
variable (T : SchemeClassicalTheory k F TateLine V dimension product fst snd point
  H CH Hgrade CHgrade cyclePullback cyclePushforward)

/-- The given pullback restricted to one cohomological degree. -/
def canonicalDegreePullback {X Y : V} (f : X ⟶ Y) (i : ℤ) :
    Hgrade Y i →ₗ[F] Hgrade X i where
  toFun a := ⟨T.pullback f a, (T.pullback f).map_mem a.property⟩
  map_add' a b := by apply Subtype.ext; exact map_add _ _ _
  map_smul' r a := by apply Subtype.ext; exact map_smul (T.pullback f).toAlgHom.toLinearMap r (a : H Y)

@[simp] theorem canonicalDegreePullback_id (X : V) (i : ℤ) (a : Hgrade X i) :
    T.canonicalDegreePullback (𝟙 X) i a = a := by
  apply Subtype.ext
  change T.pullback (𝟙 X) a = a
  rw [T.pullback_id]; rfl

@[simp] theorem canonicalDegreePullback_comp {X Y Z : V}
    (f : X ⟶ Y) (g : Y ⟶ Z) (i : ℤ) (a : Hgrade Z i) :
    T.canonicalDegreePullback (f ≫ g) i a =
      T.canonicalDegreePullback f i (T.canonicalDegreePullback g i a) := by
  apply Subtype.ext
  change T.pullback (f ≫ g) a = T.pullback f (T.pullback g a)
  rw [T.pullback_comp]; rfl

/-- Compatible values on every arrow from a presented object, including all
presentations of `S`. Defined even for schemes outside the essential image. -/
def canonicalSections (S : SchemeOverField k) (i : ℤ) :
    Submodule F (∀ X : V, (T.scheme.obj X ⟶ S) → Hgrade X i) where
  carrier := {a | ∀ (X Y : V) (f : X ⟶ Y) (h : T.scheme.obj Y ⟶ S),
    a X (T.scheme.map f ≫ h) = T.canonicalDegreePullback f i (a Y h)}
  zero_mem' := by intros X Y f h; exact (map_zero _).symm
  add_mem' := by
    intro a b ha hb X Y f h
    change a X _ + b X _ = T.canonicalDegreePullback f i (a Y h + b Y h)
    rw [ha, hb, map_add]
  smul_mem' := by
    intro r a ha X Y f h
    change r • a X _ = T.canonicalDegreePullback f i (r • a Y h)
    rw [ha, map_smul]

/-- The actual graded module of an unpresented scheme. Its carrier universe is
`max u w x`, with no resizing or choice of a small representative. -/
def canonicalEvaluation (S : SchemeOverField k) :
    GradedObject ℤ (ModuleCat.{max u w x} F) :=
  fun i ↦ ModuleCat.of F (T.canonicalSections S i)

/-- Pullback of families is precomposition on the scheme arrows. -/
def canonicalPullback {S R : SchemeOverField k} (f : S ⟶ R) (i : ℤ) :
    T.canonicalSections R i →ₗ[F] T.canonicalSections S i where
  toFun a := ⟨fun X h ↦ a.val X (h ≫ f), by
    intro X Y g h
    simpa only [Category.assoc] using a.property X Y g (h ≫ f)⟩
  map_add' a b := rfl
  map_smul' r a := rfl

@[simp] theorem canonicalPullback_apply {S R : SchemeOverField k}
    (f : S ⟶ R) (i : ℤ) (a : T.canonicalSections R i)
    (X : V) (h : T.scheme.obj X ⟶ S) :
    (T.canonicalPullback f i a).val X h = a.val X (h ≫ f) := rfl

@[simp] theorem canonicalPullback_id (S : SchemeOverField k) (i : ℤ) :
    T.canonicalPullback (𝟙 S) i = LinearMap.id := by
  ext a X h
  simp [canonicalPullback]

@[simp] theorem canonicalPullback_comp {S R Q : SchemeOverField k}
    (f : S ⟶ R) (g : R ⟶ Q) (i : ℤ) :
    T.canonicalPullback (f ≫ g) i =
      (T.canonicalPullback f i).comp (T.canonicalPullback g i) := by
  ext a X h
  simp [canonicalPullback, Category.assoc]

/-- Evaluation at the identity of a given presented object. -/
def canonicalComparison (X : V) (i : ℤ) :
    T.canonicalSections (T.scheme.obj X) i →ₗ[F] Hgrade X i where
  toFun a := a.val X (𝟙 _)
  map_add' a b := rfl
  map_smul' r a := rfl

/-- Explicit inverse: use the specified fully faithful preimage of each arrow.
This never selects an object or an isomorphism. -/
def canonicalComparisonInverse (X : V) (i : ℤ) :
    Hgrade X i →ₗ[F] T.canonicalSections (T.scheme.obj X) i where
  toFun a := ⟨fun Y h ↦ T.canonicalDegreePullback
      (T.scheme_fullyFaithful.preimage h) i a, by
    intro Y Z f h
    have he : T.scheme_fullyFaithful.preimage (T.scheme.map f ≫ h) =
        f ≫ T.scheme_fullyFaithful.preimage h := by
      apply T.scheme_fullyFaithful.map_injective
      simp
    dsimp only
    rw [he, T.canonicalDegreePullback_comp]⟩
  map_add' a b := by apply Subtype.ext; funext Y h; exact map_add _ _ _
  map_smul' r a := by apply Subtype.ext; funext Y h; exact map_smul _ _ _

/-- The comparison is an equivalence with fully explicit inverse data. -/
def canonicalComparisonEquiv (X : V) (i : ℤ) :
    T.canonicalSections (T.scheme.obj X) i ≃ₗ[F] Hgrade X i where
  __ := T.canonicalComparison X i
  invFun := T.canonicalComparisonInverse X i
  left_inv a := by
    apply Subtype.ext
    funext Y h
    change T.canonicalDegreePullback (T.scheme_fullyFaithful.preimage h) i
      (a.val X (𝟙 _)) = a.val Y h
    have ha := a.property Y X (T.scheme_fullyFaithful.preimage h) (𝟙 _)
    simpa using ha.symm
  right_inv a := by
    change T.canonicalDegreePullback (T.scheme_fullyFaithful.preimage (𝟙 _)) i a = a
    simp

/-- Universe-explicit comparison in the same module category as evaluation. -/
def canonicalComparisonLift (X : V) (i : ℤ) :
    T.canonicalSections (T.scheme.obj X) i ≃ₗ[F] ULift.{max u w} (Hgrade X i) :=
  (T.canonicalComparisonEquiv X i).trans ULift.moduleEquiv.symm

/-- Naturality of the canonical comparison for every presented scheme morphism. -/
theorem canonicalComparison_natural {X Y : V} (f : X ⟶ Y) (i : ℤ)
    (a : T.canonicalSections (T.scheme.obj Y) i) :
    T.canonicalComparison X i (T.canonicalPullback (T.scheme.map f) i a) =
      T.canonicalDegreePullback f i (T.canonicalComparison Y i a) := by
  have ha := a.property X Y f (𝟙 _)
  simpa [canonicalComparison, canonicalPullback] using ha

/-- The contravariant scheme functor, in the explicitly enlarged universe.
It restricts in particular to all actual smooth projective schemes. -/
def canonicalEvaluationFunctor :
    (SchemeOverField k)ᵒᵖ ⥤ GradedObject ℤ (ModuleCat.{max u w x} F) where
  obj S := T.canonicalEvaluation S.unop
  map f := fun i ↦ ModuleCat.ofHom (T.canonicalPullback f.unop i)
  map_id S := by
    funext i
    simp only [GradedObject.categoryOfGradedObjects_id]
    change ModuleCat.ofHom (T.canonicalPullback (𝟙 S.unop) i) = 𝟙 _
    rw [T.canonicalPullback_id]
    rfl
  map_comp f g := by
    funext i
    simp only [GradedObject.categoryOfGradedObjects_comp]
    change ModuleCat.ofHom (T.canonicalPullback (g.unop ≫ f.unop) i) =
      ModuleCat.ofHom (T.canonicalPullback f.unop i) ≫
        ModuleCat.ofHom (T.canonicalPullback g.unop i)
    rw [T.canonicalPullback_comp]
    rfl

/-- Naturality also stated directly for an arbitrary geometric morphism between
presented schemes, using the specified preimage rather than an arbitrary lift. -/
theorem canonicalComparison_scheme_natural {X Y : V}
    (f : T.scheme.obj X ⟶ T.scheme.obj Y) (i : ℤ)
    (a : T.canonicalSections (T.scheme.obj Y) i) :
    T.canonicalComparison X i (T.canonicalPullback f i a) =
      T.canonicalDegreePullback (T.scheme_fullyFaithful.preimage f) i
        (T.canonicalComparison Y i a) := by
  simpa using T.canonicalComparison_natural (T.scheme_fullyFaithful.preimage f) i a

/-- Restriction to all nonempty dimension strata, degree by degree. -/
def canonicalDimensionRestriction (S : SchemeOverField k) [Smooth S.hom] (i : ℤ) :
    T.canonicalSections S i →ₗ[F]
      (∀ d : Scheme.Hom.SmoothDimensionIndex S.hom,
        T.canonicalSections (SmoothProjectiveStrata.stratum S d) i) where
  toFun a d := T.canonicalPullback (SmoothProjectiveStrata.inclusion S d) i a
  map_add' a b := by funext d; exact map_add _ _ _
  map_smul' r a := by funext d; exact map_smul _ _ _

@[simp] theorem canonicalDimensionRestriction_apply
    (S : SchemeOverField k) [Smooth S.hom] (i : ℤ)
    (a : T.canonicalSections S i) (d : Scheme.Hom.SmoothDimensionIndex S.hom) :
    T.canonicalDimensionRestriction S i a d =
      T.canonicalPullback (SmoothProjectiveStrata.inclusion S d) i a := rfl

/-- Invertibility of the specified restriction morphism. This named proof obligation
is the only debt used by the unique inverse below; no object is selected. -/
theorem isIso_canonicalDimensionRestriction (S : SchemeOverField k)
    [Smooth S.hom] [Projective S.hom] (i : ℤ) :
    IsIso (ModuleCat.ofHom (T.canonicalDimensionRestriction S i)) := sorry

/-- The unique inverse of canonical restriction.
The invertibility obligation is exposed as `isIso_canonicalDimensionRestriction`. -/
def canonicalDimensionDecomposition (S : SchemeOverField k)
    [Smooth S.hom] [Projective S.hom] (i : ℤ) :
    T.canonicalSections S i ≃ₗ[F]
      (∀ d : Scheme.Hom.SmoothDimensionIndex S.hom,
        T.canonicalSections (SmoothProjectiveStrata.stratum S d) i) := by
  letI := T.isIso_canonicalDimensionRestriction S i
  exact (asIso (ModuleCat.ofHom (T.canonicalDimensionRestriction S i))).toLinearEquiv

@[simp] theorem canonicalDimensionDecomposition_apply (S : SchemeOverField k)
    [Smooth S.hom] [Projective S.hom] (i : ℤ) (a : T.canonicalSections S i)
    (d : Scheme.Hom.SmoothDimensionIndex S.hom) :
    T.canonicalDimensionDecomposition S i a d =
      T.canonicalPullback (SmoothProjectiveStrata.inclusion S d) i a := rfl

@[simp] theorem canonicalDimensionDecomposition_reassemble (S : SchemeOverField k)
    [Smooth S.hom] [Projective S.hom] (i : ℤ)
    (a : ∀ d : Scheme.Hom.SmoothDimensionIndex S.hom,
      T.canonicalSections (SmoothProjectiveStrata.stratum S d) i)
    (d : Scheme.Hom.SmoothDimensionIndex S.hom) :
    T.canonicalPullback (SmoothProjectiveStrata.inclusion S d) i
      ((T.canonicalDimensionDecomposition S i).symm a) = a d := by
  exact congrFun ((T.canonicalDimensionDecomposition S i).apply_symm_apply a) d

@[simp] theorem canonicalDimensionDecomposition_reassemble_restrict (S : SchemeOverField k)
    [Smooth S.hom] [Projective S.hom] (i : ℤ) (a : T.canonicalSections S i) :
    (T.canonicalDimensionDecomposition S i).symm
      (fun d ↦ T.canonicalPullback (SmoothProjectiveStrata.inclusion S d) i a) = a :=
  (T.canonicalDimensionDecomposition S i).symm_apply_apply a

end WeilCohomology.SchemeClassicalTheory
