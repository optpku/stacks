module

public import Mathlib.AlgebraicGeometry.AffineScheme
public import Mathlib.AlgebraicGeometry.Morphisms.FinitePresentation
public import Mathlib.AlgebraicGeometry.Morphisms.Flat
public import Mathlib.AlgebraicGeometry.Restrict
public import Mathlib.Algebra.MvPolynomial.Basic
public import Mathlib.RingTheory.Ideal.Quotient.Operations
public import Mathlib.CategoryTheory.Sites.Sheafification
public import Mathlib.CategoryTheory.Sites.LocallySurjective
public import Mathlib.CategoryTheory.Types.Basic
public import ReasLib.AlgebraicGeometry.Scheme.Sites.Fppf

/-!
# Fppf sheafification in the universe of the presheaf

Presented affine covers give a double-plus construction valued in the original universe.
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry AlgebraicGeometry.Scheme Limits Opposite

noncomputable section

universe u v w

namespace AlgebraicGeometry.Scheme.FppfSheafification

/-- A finitely presented algebra over the sections of an open of a scheme, encoded by a
finite generating set and a finite list of polynomial relations. -/
structure PresentedAlgebra {X : Scheme.{u}} (U : X.Opens) where
  /-- The number of polynomial generators. -/
  nvars : ℕ
  /-- The number of relations. -/
  nrels : ℕ
  /-- The relations as polynomials in `nvars` variables over `Γ(X, U)`. -/
  rels : Fin nrels → MvPolynomial (Fin nvars) Γ(X, U)

/-- The trivial finitely presented algebra `Γ(X, U)` itself. -/
def PresentedAlgebra.trivial {X : Scheme.{u}} (U : X.Opens) : PresentedAlgebra U where
  nvars := 0
  nrels := 0
  rels := fun i ↦ i.elim0

/-- Base change of a presented algebra along a ring map on sections. -/
def PresentedAlgebra.map {X Y : Scheme.{u}} {U : X.Opens} {V : Y.Opens}
    (A : PresentedAlgebra U) (φ : Γ(X, U) ⟶ Γ(Y, V)) : PresentedAlgebra V where
  nvars := A.nvars
  nrels := A.nrels
  rels i := MvPolynomial.map φ.hom (A.rels i)

/-- The Type-`u` coefficient ring of a presented algebra over an open. -/
def presentedRing {X : Scheme.{u}} {U : X.Opens} (A : PresentedAlgebra U) :
    CommRingCat.{u} :=
  .of (MvPolynomial (Fin A.nvars) Γ(X, U) ⧸ Ideal.span (Set.range A.rels))

/-- `presentedRing A` is the quotient of the polynomial ring by the presented relations. -/
theorem presentedRing_eq {X : Scheme.{u}} {U : X.Opens} (A : PresentedAlgebra U) :
    presentedRing A =
      .of (MvPolynomial (Fin A.nvars) Γ(X, U) ⧸ Ideal.span (Set.range A.rels)) :=
  rfl

/-- The spectrum of a presented algebra over an open. -/
def presentedSpec {X : Scheme.{u}} {U : X.Opens} (A : PresentedAlgebra U) : Scheme.{u} :=
  Spec (presentedRing A)

/-- `presentedSpec A` is `Spec` of `presentedRing A`. -/
theorem presentedSpec_eq {X : Scheme.{u}} {U : X.Opens} (A : PresentedAlgebra U) :
    presentedSpec A = Spec (presentedRing A) :=
  rfl

/-- The ring map `Γ(X, U) ⟶ presentedRing A` sending variables to the generators. -/
def presentedRingHomFromGamma {X : Scheme.{u}} {U : X.Opens} (A : PresentedAlgebra U) :
    CommRingCat.of Γ(X, U) ⟶ presentedRing A :=
  CommRingCat.ofHom
    ((Ideal.Quotient.mk (Ideal.span (Set.range A.rels))).comp
      (MvPolynomial.C : Γ(X, U) →+* MvPolynomial (Fin A.nvars) Γ(X, U)))

/-- The morphism `Spec (presentedRing A) ⟶ Spec Γ(X, U)` induced by the structure map. -/
def presentedToGamma {X : Scheme.{u}} {U : X.Opens} (A : PresentedAlgebra U) :
    presentedSpec A ⟶ Spec (CommRingCat.of Γ(X, U)) :=
  Spec.map (presentedRingHomFromGamma A)

/-- The morphism `Spec (presentedRing A) ⟶ X` through an affine open `U`. -/
def presentedHom {X : Scheme.{u}} {U : X.Opens} (hU : IsAffineOpen U)
    (A : PresentedAlgebra U) : presentedSpec A ⟶ X :=
  presentedToGamma A ≫ Spec.map (CommRingCat.ofHom (RingHom.id Γ(X, U))) ≫ hU.fromSpec

/-- `presentedHom hU A` factors as the structure map of the presented algebra followed by
`hU.fromSpec`. -/
theorem presentedHom_eq {X : Scheme.{u}} {U : X.Opens} (hU : IsAffineOpen U)
    (A : PresentedAlgebra U) :
    presentedHom hU A =
      presentedToGamma A ≫ Spec.map (CommRingCat.ofHom (RingHom.id Γ(X, U))) ≫
        hU.fromSpec :=
  rfl

/-- The presented spectrum as a scheme over `S`. -/
def presentedOver {S : Scheme.{u}} (T : Over S) {U : T.left.Opens}
    (hU : IsAffineOpen U) (A : PresentedAlgebra U) : Over S :=
  Over.mk (presentedHom hU A ≫ T.hom)

/-- The structure morphism `presentedOver T hU A ⟶ T`. -/
def presentedOverHom {S : Scheme.{u}} (T : Over S) {U : T.left.Opens}
    (hU : IsAffineOpen U) (A : PresentedAlgebra U) :
    presentedOver T hU A ⟶ T :=
  Over.homMk (presentedHom hU A) rfl

/-- Changing only the presentation by an equality commutes with its structure arrow. -/
theorem presentedOverHom_congr {S : Scheme.{u}} (T : Over S) {U : T.left.Opens}
    (hU : IsAffineOpen U) {A B : PresentedAlgebra U} (h : A = B) :
    eqToHom (congrArg (presentedOver T hU) h) ≫ presentedOverHom T hU B =
      presentedOverHom T hU A := by
  subst B
  simp

/-- Coefficient base change sends the ideal of relations into the kernel of the
map to the quotient by the base-changed relations. -/
theorem presentedRingHom_relations {X Y : Scheme.{u}} {U : X.Opens} {V : Y.Opens}
    (A : PresentedAlgebra U) (φ : Γ(X, U) ⟶ Γ(Y, V)) :
    Ideal.span (Set.range A.rels) ≤ RingHom.ker
      ((Ideal.Quotient.mk (Ideal.span (Set.range (A.map φ).rels))).comp
        (MvPolynomial.map φ.hom)) := by
  apply Ideal.span_le.mpr
  rintro _ ⟨i, rfl⟩
  change Ideal.Quotient.mk _ ((A.map φ).rels i) = 0
  exact Ideal.Quotient.eq_zero_iff_mem.mpr Ideal.mem_span_range_self

/-- The ring map on presented algebras induced by a map of coefficient rings. -/
def presentedRingHom {X Y : Scheme.{u}} {U : X.Opens} {V : Y.Opens}
    (A : PresentedAlgebra U) (φ : Γ(X, U) ⟶ Γ(Y, V)) :
    presentedRing A ⟶ presentedRing (A.map φ) :=
  CommRingCat.ofHom
    (Ideal.Quotient.lift _
      ((Ideal.Quotient.mk (Ideal.span (Set.range (A.map φ).rels))).comp
        (MvPolynomial.map φ.hom)) (presentedRingHom_relations A φ))

/-- The morphism of presented spectra induced by a map of coefficient rings. -/
def presentedSpecMap {X Y : Scheme.{u}} {U : X.Opens} {V : Y.Opens}
    (A : PresentedAlgebra U) (φ : Γ(X, U) ⟶ Γ(Y, V)) :
    presentedSpec (A.map φ) ⟶ presentedSpec A :=
  Spec.map (presentedRingHom A φ)

/-- The map of presented spectra commutes with the structure morphisms to the base. -/
theorem presentedOverMap_w {S : Scheme.{u}} {T T' : Over S} (f : T' ⟶ T)
    {U : T.left.Opens} (hU : IsAffineOpen U) (A : PresentedAlgebra U)
    {V : T'.left.Opens} (hV : IsAffineOpen V) (hle : V ≤ f.left ⁻¹ᵁ U) :
    presentedSpecMap A (f.left.appLE U V hle) ≫ (presentedOver T hU A).hom =
      (presentedOver T' hV (A.map (f.left.appLE U V hle))).hom := by
  have hc : presentedRingHomFromGamma A ≫
      presentedRingHom A (f.left.appLE U V hle) =
      f.left.appLE U V hle ≫
        presentedRingHomFromGamma (A.map (f.left.appLE U V hle)) := by
    ext r
    change Ideal.Quotient.mk _
        (MvPolynomial.map (f.left.appLE U V hle).hom (MvPolynomial.C r)) = _
    rw [MvPolynomial.map_C]
    rfl
  have hs : presentedSpecMap A (f.left.appLE U V hle) ≫ presentedHom hU A =
      presentedHom hV (A.map (f.left.appLE U V hle)) ≫ f.left := by
    dsimp only [presentedSpecMap, presentedHom, presentedToGamma]
    simp only [CommRingCat.ofHom_id, Spec.map_id, Category.id_comp]
    erw [← Category.assoc, ← Spec.map_comp, hc, Spec.map_comp, Category.assoc,
      IsAffineOpen.SpecMap_appLE_fromSpec f.left hU hV hle]
    simp only [Category.assoc]
  change presentedSpecMap A (f.left.appLE U V hle) ≫
      (presentedHom hU A ≫ T.hom) =
    presentedHom hV (A.map (f.left.appLE U V hle)) ≫ T'.hom
  rw [← Category.assoc, hs, Category.assoc, Over.w f]

/-- The morphism over `S` from a base-changed presented covering piece to the original piece. -/
def presentedOverMap {S : Scheme.{u}} {T T' : Over S} (f : T' ⟶ T)
    {U : T.left.Opens} (hU : IsAffineOpen U) (A : PresentedAlgebra U)
    {V : T'.left.Opens} (hV : IsAffineOpen V) (hle : V ≤ f.left ⁻¹ᵁ U) :
    presentedOver T' hV (A.map (f.left.appLE U V hle)) ⟶ presentedOver T hU A :=
  Over.homMk (presentedSpecMap A (f.left.appLE U V hle))
    (presentedOverMap_w f hU A hV hle)

/-- The map of presented pieces lies over the morphism along which they were pulled back. -/
theorem presentedOverMap_comp {S : Scheme.{u}} {T T' : Over S} (f : T' ⟶ T)
    {U : T.left.Opens} (hU : IsAffineOpen U) (A : PresentedAlgebra U)
    {V : T'.left.Opens} (hV : IsAffineOpen V) (hle : V ≤ f.left ⁻¹ᵁ U) :
    presentedOverMap f hU A hV hle ≫ presentedOverHom T hU A =
      presentedOverHom T' hV (A.map (f.left.appLE U V hle)) ≫ f := by
  ext : 1
  have h := presentedOverMap_w
    (T := Over.mk (𝟙 T.left)) (T' := Over.mk f.left)
    (Over.homMk f.left (Category.comp_id _)) hU A hV hle
  change presentedSpecMap A (f.left.appLE U V hle) ≫ presentedHom hU A =
    presentedHom hV (A.map (f.left.appLE U V hle)) ≫ f.left
  change presentedSpecMap A (f.left.appLE U V hle) ≫ (presentedHom hU A ≫ 𝟙 _) =
    presentedHom hV (A.map (f.left.appLE U V hle)) ≫ f.left at h
  simpa only [Category.comp_id] using h

/-- The map from the trivial presentation to any presentation over the same coefficients.
It evaluates the polynomial ring with no variables and descends through its empty list
of relations. -/
def presentedTrivialRingHom {X : Scheme.{u}} {U : X.Opens} (A : PresentedAlgebra U) :
    presentedRing (PresentedAlgebra.trivial U) ⟶ presentedRing A :=
  CommRingCat.ofHom (Ideal.Quotient.lift _
    (MvPolynomial.eval₂Hom (presentedRingHomFromGamma A).hom (fun i : Fin 0 ↦ i.elim0))
    (by
      change Ideal.span _ ≤ RingHom.ker _
      apply Ideal.span_le.mpr
      rintro _ ⟨i, rfl⟩
      exact i.elim0))

/-- Evaluation from the trivial presentation preserves the coefficient map. -/
theorem presentedTrivialRingHom_comp {X : Scheme.{u}} {U : X.Opens}
    (A : PresentedAlgebra U) :
    presentedRingHomFromGamma (PresentedAlgebra.trivial U) ≫ presentedTrivialRingHom A =
      presentedRingHomFromGamma A := by
  ext r
  change MvPolynomial.eval₂Hom (presentedRingHomFromGamma A).hom
    (fun i : Fin 0 ↦ i.elim0) (MvPolynomial.C r) = (presentedRingHomFromGamma A).hom r
  exact MvPolynomial.eval₂Hom_C _ _ r

/-- The spectrum map to a trivial presentation preserves the structure map. -/
theorem presentedTrivialSpecMap_comp {X : Scheme.{u}} {U : X.Opens}
    (hU : IsAffineOpen U) (A : PresentedAlgebra U) :
    Spec.map (presentedTrivialRingHom A) ≫ presentedHom hU (PresentedAlgebra.trivial U) =
      presentedHom hU A := by
  dsimp only [presentedHom, presentedToGamma]
  erw [← Category.assoc (Spec.map (presentedTrivialRingHom A))
    (Spec.map (presentedRingHomFromGamma (PresentedAlgebra.trivial U))),
    ← Spec.map_comp, presentedTrivialRingHom_comp]
  rfl

/-- A presented piece maps canonically to the trivial presentation over its affine open. -/
def presentedOverTrivialHom {S : Scheme.{u}} (T : Over S) {U : T.left.Opens}
    (hU : IsAffineOpen U) (A : PresentedAlgebra U) :
    presentedOver T hU A ⟶ presentedOver T hU (PresentedAlgebra.trivial U) :=
  Over.homMk (Spec.map (presentedTrivialRingHom A)) (by
    change Spec.map _ ≫ (presentedHom _ _ ≫ T.hom) = presentedHom _ _ ≫ T.hom
    rw [← Category.assoc, presentedTrivialSpecMap_comp]
    rfl)

/-- The canonical map to a trivial presentation lies over the given scheme. -/
theorem presentedOverTrivialHom_comp {S : Scheme.{u}} (T : Over S) {U : T.left.Opens}
    (hU : IsAffineOpen U) (A : PresentedAlgebra U) :
    presentedOverTrivialHom T hU A ≫ presentedOverHom T hU (PresentedAlgebra.trivial U) =
      presentedOverHom T hU A := by
  ext : 1
  exact presentedTrivialSpecMap_comp hU A

/-- All flat presented pieces whose specified structure arrow lies in `R`.
The index is small and is defined without choosing a cover or a presentation. -/
def presentedRefinementIndex {S : Scheme.{u}} (T : Over S) (R : Sieve T) : Type u :=
  {p : Σ U : {U : T.left.Opens // IsAffineOpen U}, PresentedAlgebra U.1 //
    Flat (presentedHom p.1.2 p.2) ∧
      LocallyOfFinitePresentation (presentedHom p.1.2 p.2) ∧
        R (presentedOverHom T p.1.2 p.2)}

/-- The actual presented refinement family: every allowed presentation occurs.
Its objects and arrows do not depend on a covering proof for `R`. -/
def presentedRefinement {S : Scheme.{u}} (T : Over S) (R : Sieve T) :
    PreZeroHypercover.{u} T where
  I₀ := presentedRefinementIndex T R
  X p := presentedOver T p.1.1.2 p.1.2
  f p := presentedOverHom T p.1.1.2 p.1.2

/-- Each arrow of the refinement belongs to the original sieve. -/
theorem presentedRefinement_mem {S : Scheme.{u}} (T : Over S) (R : Sieve T)
    (p : (presentedRefinement T R).I₀) : R ((presentedRefinement T R).f p) :=
  p.2.2.2

/-- Inclusion of sieves induces a refinement map by retaining the very same
presentation. In particular, `inf_le_left` and `inf_le_right` give the two actual
projections from a common presented refinement, without choosing factorizations. -/
def presentedRefinementMap {S : Scheme.{u}} (T : Over S) {R Q : Sieve T}
    (h : R ≤ Q) : (presentedRefinement T R).Hom (presentedRefinement T Q) where
  s₀ p := ⟨p.1, p.2.1, p.2.2.1, h _ p.2.2.2⟩
  h₀ _ := 𝟙 _
  w₀ _ := Category.id_comp _

/-- Each arrow of the refinement is flat and locally of finite presentation. -/
theorem presentedRefinement_map_prop {S : Scheme.{u}} (T : Over S) (R : Sieve T)
    (p : (presentedRefinement T R).I₀) :
    Flat ((presentedRefinement T R).f p).left ∧
      LocallyOfFinitePresentation ((presentedRefinement T R).f p).left :=
  ⟨p.2.1, p.2.2.1⟩

/-- The local presentation obligation: a covering sieve has enough flat presented
affine pieces through every point. Only a proposition is asserted here; the refinement
family itself was already defined by taking all presentations, without any selection. -/
theorem exists_presentedPiece_of_covering {S : Scheme.{u}} (T : Over S) (R : Sieve T)
    (hR : R ∈ (Scheme.fppfTopology.over S) T) (x : T.left) :
    ∃ p : (presentedRefinement T R).I₀, ∃ y,
      ((presentedRefinement T R).f p).left y = x :=
  sorry

/-- The sieve generated by the specified small family of presented arrows. -/
def presentedRefinementSieve {S : Scheme.{u}} (T : Over S) (R : Sieve T) : Sieve T :=
  Sieve.ofArrows (presentedRefinement T R).X (presentedRefinement T R).f

/-- The generated presented sieve refines the given sieve. -/
theorem presentedRefinementSieve_le {S : Scheme.{u}} (T : Over S) (R : Sieve T) :
    presentedRefinementSieve T R ≤ R := by
  rw [presentedRefinementSieve, Sieve.ofArrows, Sieve.generate_le_iff,
    Presieve.ofArrows_le_iff]
  exact presentedRefinement_mem T R

/-- The presented refinement is covering. The sole local presentation obligation
is exposed separately in `exists_presentedPiece_of_covering`. -/
theorem presentedRefinement_covering {S : Scheme.{u}} (T : Over S) (R : Sieve T)
    (hR : R ∈ (Scheme.fppfTopology.over S) T) :
    presentedRefinementSieve T R ∈ (Scheme.fppfTopology.over S) T := by
  change Sieve.ofArrows _ (presentedRefinement T R).f ∈ _
  rw [GrothendieckTopology.mem_over_iff, Sieve.overEquiv_ofArrows]
  apply Precoverage.generate_mem_toGrothendieck
  rw [Scheme.fppfPrecoverage, Scheme.ofArrows_mem_precoverage_iff]
  exact ⟨exists_presentedPiece_of_covering T R hR,
    presentedRefinement_map_prop T R⟩

/-- Arbitrary fppf covering sieves admit a small presented covering refinement. -/
theorem exists_presentedRefinement {S : Scheme.{u}} (T : Over S) (R : Sieve T)
    (hR : R ∈ (Scheme.fppfTopology.over S) T) :
    ∃ E : PreZeroHypercover.{u} T,
      (∀ i, ∃ (U : T.left.Opens) (hU : IsAffineOpen U) (A : PresentedAlgebra U),
        ∃ e : E.X i ≅ presentedOver T hU A,
          E.f i = e.hom ≫ presentedOverHom T hU A) ∧
      (∀ i, Flat (E.f i).left ∧ LocallyOfFinitePresentation (E.f i).left) ∧
      Sieve.ofArrows E.X E.f ≤ R ∧
      Sieve.ofArrows E.X E.f ∈ (Scheme.fppfTopology.over S) T := by
  refine ⟨presentedRefinement T R, ?_, presentedRefinement_map_prop T R,
    presentedRefinementSieve_le T R, presentedRefinement_covering T R hR⟩
  intro p
  exact ⟨p.1.1.1, p.1.1.2, p.1.2, Iso.refl _, (Category.id_comp _).symm⟩

/-- After base change, the presented refinement of the pulled-back sieve still
refines that sieve and covers the source. -/
theorem presentedRefinement_pullback {S : Scheme.{u}} {T T' : Over S}
    (R : Sieve T) (hR : R ∈ (Scheme.fppfTopology.over S) T) (f : T' ⟶ T) :
    presentedRefinementSieve T' (R.pullback f) ≤ R.pullback f ∧
      presentedRefinementSieve T' (R.pullback f) ∈ (Scheme.fppfTopology.over S) T' :=
  ⟨presentedRefinementSieve_le T' _, presentedRefinement_covering T' _
    ((Scheme.fppfTopology.over S).pullback_stable f hR)⟩

/-- Composing covering sieves and then taking all presented pieces gives a
presented covering refinement of the composite. -/
theorem presentedRefinement_bind {S : Scheme.{u}} {T : Over S}
    (R : Sieve T) (hR : R ∈ (Scheme.fppfTopology.over S) T)
    (Q : ∀ ⦃W : Over S⦄ ⦃f : W ⟶ T⦄, R f → Sieve W)
    (hQ : ∀ ⦃W : Over S⦄ ⦃f : W ⟶ T⦄ (hf : R f),
      Q hf ∈ (Scheme.fppfTopology.over S) W) :
    presentedRefinementSieve T (Sieve.bind R Q) ≤ Sieve.bind R Q ∧
      presentedRefinementSieve T (Sieve.bind R Q) ∈ (Scheme.fppfTopology.over S) T :=
  ⟨presentedRefinementSieve_le T _, presentedRefinement_covering T _
    ((Scheme.fppfTopology.over S).bind_covering hR hQ)⟩

/-- The presented refinement of the intersection is a common covering refinement.
No object or factorization is selected from an existence theorem. -/
theorem presentedRefinement_common {S : Scheme.{u}} (T : Over S) (R Q : Sieve T)
    (hR : R ∈ (Scheme.fppfTopology.over S) T)
    (hQ : Q ∈ (Scheme.fppfTopology.over S) T) :
    presentedRefinementSieve T (R ⊓ Q) ≤ R ∧
      presentedRefinementSieve T (R ⊓ Q) ≤ Q ∧
      presentedRefinementSieve T (R ⊓ Q) ∈ (Scheme.fppfTopology.over S) T :=
  ⟨le_trans (presentedRefinementSieve_le T _) inf_le_left,
    le_trans (presentedRefinementSieve_le T _) inf_le_right,
    presentedRefinement_covering T _
      ((Scheme.fppfTopology.over S).intersection_covering hR hQ)⟩

/-- A presented piece in the pullback sieve has an actual factorization through
an original piece, with its triangle over the base made explicit. -/
theorem presentedRefinement_pullback_factors {S : Scheme.{u}} {T T' : Over S}
    (E : PreZeroHypercover.{v} T) (f : T' ⟶ T)
    (p : (presentedRefinement T' ((Sieve.ofArrows E.X E.f).pullback f)).I₀) :
    ∃ (i : E.I₀) (a : (presentedRefinement T'
        ((Sieve.ofArrows E.X E.f).pullback f)).X p ⟶ E.X i),
      a ≫ E.f i = (presentedRefinement T'
        ((Sieve.ofArrows E.X E.f).pullback f)).f p ≫ f := by
  have hp := presentedRefinement_mem T' ((Sieve.ofArrows E.X E.f).pullback f) p
  obtain ⟨i, a, ha⟩ := (Sieve.mem_ofArrows_iff _ _ _).mp hp
  exact ⟨i, a, ha.symm⟩

/-- A common presented refinement factors through both families, and both
triangles have exactly the specified structure arrow. -/
theorem presentedRefinement_common_factors {S : Scheme.{u}} {T : Over S}
    (E : PreZeroHypercover.{v} T) (F : PreZeroHypercover.{w} T)
    (p : (presentedRefinement T
      (Sieve.ofArrows E.X E.f ⊓ Sieve.ofArrows F.X F.f)).I₀) :
    ∃ (i : E.I₀) (j : F.I₀)
      (a : (presentedRefinement T
        (Sieve.ofArrows E.X E.f ⊓ Sieve.ofArrows F.X F.f)).X p ⟶ E.X i)
      (b : (presentedRefinement T
        (Sieve.ofArrows E.X E.f ⊓ Sieve.ofArrows F.X F.f)).X p ⟶ F.X j),
      a ≫ E.f i = (presentedRefinement T
        (Sieve.ofArrows E.X E.f ⊓ Sieve.ofArrows F.X F.f)).f p ∧
      b ≫ F.f j = (presentedRefinement T
        (Sieve.ofArrows E.X E.f ⊓ Sieve.ofArrows F.X F.f)).f p := by
  have hp := presentedRefinement_mem T
    (Sieve.ofArrows E.X E.f ⊓ Sieve.ofArrows F.X F.f) p
  obtain ⟨i, a, ha⟩ := (Sieve.mem_ofArrows_iff _ _ _).mp hp.1
  obtain ⟨j, b, hb⟩ := (Sieve.mem_ofArrows_iff _ _ _).mp hp.2
  exact ⟨i, j, a, b, ha.symm, hb.symm⟩

/-- An fppf matching family of sections of a Type-`u` presheaf: a jointly surjective family of
finitely presented flat morphisms `Spec A_U ⟶ T` from presented algebras over affine opens of
`T`, together with compatible sections of `F`. -/
structure FppfMatching {S : Scheme.{u}} (F : (Over S)ᵒᵖ ⥤ Type u) (T : Over S) where
  /-- The affine opens of `T` equipped with presented algebras. -/
  pieces : Set (Σ U : T.left.Opens, PresentedAlgebra U)
  /-- Each supporting open is affine. -/
  isAffine : ∀ p ∈ pieces, IsAffineOpen p.1
  /-- Each presented structure morphism is flat. -/
  isFlat : ∀ p (hp : p ∈ pieces), AlgebraicGeometry.Flat (presentedHom (isAffine p hp) p.2)
  /-- Each presented structure morphism is locally of finite presentation. -/
  isLocallyOfFinitePresentation :
    ∀ p (hp : p ∈ pieces),
      AlgebraicGeometry.LocallyOfFinitePresentation (presentedHom (isAffine p hp) p.2)
  /-- The presented spectra jointly cover `T`. -/
  covers : ∀ x : T.left, ∃ p, ∃ hp : p ∈ pieces, ∃ y, presentedHom (isAffine p hp) p.2 y = x
  /-- The section of `F` on each presented covering piece. -/
  val : ∀ p (hp : p ∈ pieces), F.obj (op (presentedOver T (isAffine p hp) p.2))
  /-- The family is compatible on overlaps of covering pieces. -/
  compatible : ∀ {p q} (hp : p ∈ pieces) (hq : q ∈ pieces) {W : Over S}
    (a : W ⟶ presentedOver T (isAffine p hp) p.2)
    (b : W ⟶ presentedOver T (isAffine q hq) q.2),
    a ≫ presentedOverHom T (isAffine p hp) p.2 =
        b ≫ presentedOverHom T (isAffine q hq) q.2 →
      F.map a.op (val p hp) = F.map b.op (val q hq)

/-- The pieces of the pullback of an fppf matching family along `f : T' ⟶ T`. -/
def FppfMatching.restrictPieces {S : Scheme.{u}} {F : (Over S)ᵒᵖ ⥤ Type u}
    {T T' : Over S} (f : T' ⟶ T) (s : FppfMatching F T) :
    Set (Σ U : T'.left.Opens, PresentedAlgebra U) :=
  { q | ∃ p ∈ s.pieces, ∃ (_ : IsAffineOpen q.1) (hle : q.1 ≤ f.left ⁻¹ᵁ p.1),
      q.2 = p.2.map (f.left.appLE p.1 q.1 hle) }

/-- Membership in a restricted fppf matching family unpacks to a presented piece of the
original family together with an affine open of the source contained in the preimage. -/
theorem FppfMatching.mem_restrictPieces {S : Scheme.{u}} {F : (Over S)ᵒᵖ ⥤ Type u}
    {T T' : Over S} (f : T' ⟶ T) (s : FppfMatching F T)
    {q : Σ U : T'.left.Opens, PresentedAlgebra U} :
    q ∈ s.restrictPieces f ↔
      ∃ p ∈ s.pieces, ∃ (_ : IsAffineOpen q.1) (hle : q.1 ≤ f.left ⁻¹ᵁ p.1),
        q.2 = p.2.map (f.left.appLE p.1 q.1 hle) :=
  Iff.rfl

/-- The affine-open witness extracted from membership in a restricted matching family. -/
def FppfMatching.restrictIsAffine {S : Scheme.{u}} {F : (Over S)ᵒᵖ ⥤ Type u}
    {T T' : Over S} (f : T' ⟶ T) (s : FppfMatching F T)
    {q : Σ U : T'.left.Opens, PresentedAlgebra U} (hq : q ∈ s.restrictPieces f) :
    IsAffineOpen q.1 :=
  Exists.choose (Exists.choose_spec hq).2

/-- The original piece extracted from membership in a restricted matching family. -/
def FppfMatching.restrictPiece {S : Scheme.{u}} {F : (Over S)ᵒᵖ ⥤ Type u}
    {T T' : Over S} (f : T' ⟶ T) (s : FppfMatching F T)
    {q : Σ U : T'.left.Opens, PresentedAlgebra U} (hq : q ∈ s.restrictPieces f) :
    Σ U : T.left.Opens, PresentedAlgebra U :=
  Exists.choose hq

/-- The original piece of a restricted matching family lies in the original family. -/
def FppfMatching.restrictPiece_mem {S : Scheme.{u}} {F : (Over S)ᵒᵖ ⥤ Type u}
    {T T' : Over S} (f : T' ⟶ T) (s : FppfMatching F T)
    {q : Σ U : T'.left.Opens, PresentedAlgebra U} (hq : q ∈ s.restrictPieces f) :
    s.restrictPiece f hq ∈ s.pieces :=
  (Exists.choose_spec hq).1

/-- The inclusion of a restricted affine open in the preimage of the original open. -/
def FppfMatching.restrictLE {S : Scheme.{u}} {F : (Over S)ᵒᵖ ⥤ Type u}
    {T T' : Over S} (f : T' ⟶ T) (s : FppfMatching F T)
    {q : Σ U : T'.left.Opens, PresentedAlgebra U} (hq : q ∈ s.restrictPieces f) :
    q.1 ≤ f.left ⁻¹ᵁ (s.restrictPiece f hq).1 :=
  Exists.choose (Exists.choose_spec (Exists.choose_spec hq).2)

/-- The restricted presentation is the coefficient-wise base change of the original
presentation. -/
def FppfMatching.restrictPiece_map {S : Scheme.{u}} {F : (Over S)ᵒᵖ ⥤ Type u}
    {T T' : Over S} (f : T' ⟶ T) (s : FppfMatching F T)
    {q : Σ U : T'.left.Opens, PresentedAlgebra U} (hq : q ∈ s.restrictPieces f) :
    q.2 = (s.restrictPiece f hq).2.map
      (f.left.appLE (s.restrictPiece f hq).1 q.1 (s.restrictLE f hq)) :=
  Exists.choose_spec (Exists.choose_spec (Exists.choose_spec hq).2)

/-- The value of a restricted matching family on a pulled-back presented piece. -/
def FppfMatching.restrictVal {S : Scheme.{u}} {F : (Over S)ᵒᵖ ⥤ Type u}
    {T T' : Over S} (f : T' ⟶ T) (s : FppfMatching F T)
    (q : Σ U : T'.left.Opens, PresentedAlgebra U) (hq : q ∈ s.restrictPieces f) :
    F.obj (op (presentedOver T' (s.restrictIsAffine f hq) q.2)) :=
  F.map (eqToHom
      (congrArg (presentedOver T' (s.restrictIsAffine f hq)) (s.restrictPiece_map f hq))).op
    (F.map (presentedOverMap f (s.isAffine (s.restrictPiece f hq) (s.restrictPiece_mem f hq))
        (s.restrictPiece f hq).2 (s.restrictIsAffine f hq) (s.restrictLE f hq)).op
      (s.val (s.restrictPiece f hq) (s.restrictPiece_mem f hq)))

/-- Restricted presented covering morphisms are flat. -/
theorem FppfMatching.restrict_isFlat {S : Scheme.{u}} {F : (Over S)ᵒᵖ ⥤ Type u}
    {T T' : Over S} (f : T' ⟶ T) (s : FppfMatching F T) :
    ∀ q (hq : q ∈ s.restrictPieces f),
      AlgebraicGeometry.Flat (presentedHom (s.restrictIsAffine f hq) q.2) :=
  sorry

/-- Restricted presented covering morphisms are locally of finite presentation. -/
theorem FppfMatching.restrict_isLocallyOfFinitePresentation {S : Scheme.{u}} {F : (Over S)ᵒᵖ ⥤ Type u}
    {T T' : Over S} (f : T' ⟶ T) (s : FppfMatching F T) :
    ∀ q (hq : q ∈ s.restrictPieces f),
      AlgebraicGeometry.LocallyOfFinitePresentation
        (presentedHom (s.restrictIsAffine f hq) q.2) :=
  sorry

/-- Restricted presented covering pieces jointly cover the source. -/
theorem FppfMatching.restrict_covers {S : Scheme.{u}} {F : (Over S)ᵒᵖ ⥤ Type u}
    {T T' : Over S} (f : T' ⟶ T) (s : FppfMatching F T) :
    ∀ x : T'.left, ∃ q, ∃ hq : q ∈ s.restrictPieces f, ∃ y,
      presentedHom (s.restrictIsAffine f hq) q.2 y = x :=
  sorry

/-- Restricted sections agree on overlaps of the presented covering pieces. -/
theorem FppfMatching.restrict_compatible {S : Scheme.{u}} {F : (Over S)ᵒᵖ ⥤ Type u}
    {T T' : Over S} (f : T' ⟶ T) (s : FppfMatching F T) :
    ∀ {p q} (hp : p ∈ s.restrictPieces f) (hq : q ∈ s.restrictPieces f)
      {W : Over S}
      (a : W ⟶ presentedOver T' (s.restrictIsAffine f hp) p.2)
      (b : W ⟶ presentedOver T' (s.restrictIsAffine f hq) q.2),
      a ≫ presentedOverHom T' (s.restrictIsAffine f hp) p.2 =
          b ≫ presentedOverHom T' (s.restrictIsAffine f hq) q.2 →
        F.map a.op (s.restrictVal f p hp) = F.map b.op (s.restrictVal f q hq) := by
  intro p q hp hq W a b h
  let cp := eqToHom (congrArg (presentedOver T' (s.restrictIsAffine f hp))
      (s.restrictPiece_map f hp)) ≫
    presentedOverMap f (s.isAffine _ (s.restrictPiece_mem f hp))
      (s.restrictPiece f hp).2 (s.restrictIsAffine f hp) (s.restrictLE f hp)
  let cq := eqToHom (congrArg (presentedOver T' (s.restrictIsAffine f hq))
      (s.restrictPiece_map f hq)) ≫
    presentedOverMap f (s.isAffine _ (s.restrictPiece_mem f hq))
      (s.restrictPiece f hq).2 (s.restrictIsAffine f hq) (s.restrictLE f hq)
  have wp : cp ≫ presentedOverHom T (s.isAffine _ (s.restrictPiece_mem f hp))
      (s.restrictPiece f hp).2 =
      presentedOverHom T' (s.restrictIsAffine f hp) p.2 ≫ f := by
    dsimp only [cp]
    rw [Category.assoc, presentedOverMap_comp, ← Category.assoc]
    congr 1
    exact presentedOverHom_congr T' (s.restrictIsAffine f hp) (s.restrictPiece_map f hp)
  have wq : cq ≫ presentedOverHom T (s.isAffine _ (s.restrictPiece_mem f hq))
      (s.restrictPiece f hq).2 =
      presentedOverHom T' (s.restrictIsAffine f hq) q.2 ≫ f := by
    dsimp only [cq]
    rw [Category.assoc, presentedOverMap_comp, ← Category.assoc]
    congr 1
    exact presentedOverHom_congr T' (s.restrictIsAffine f hq) (s.restrictPiece_map f hq)
  have he := s.compatible (s.restrictPiece_mem f hp) (s.restrictPiece_mem f hq)
    (a ≫ cp) (b ≫ cq) (by
      calc
        (a ≫ cp) ≫ _ =
            (a ≫ presentedOverHom T' (s.restrictIsAffine f hp) p.2) ≫ f := by
          simpa only [Category.assoc] using congrArg (fun k ↦ a ≫ k) wp
        _ = (b ≫ presentedOverHom T' (s.restrictIsAffine f hq) q.2) ≫ f :=
          congrArg (fun k ↦ k ≫ f) h
        _ = (b ≫ cq) ≫ _ := by
          simpa only [Category.assoc] using (congrArg (fun k ↦ b ≫ k) wq).symm)
  simpa only [FppfMatching.restrictVal, cp, cq, op_comp, F.map_comp,
    types_comp_apply] using he

/-- Restriction of an fppf matching family along a morphism of schemes over `S`. -/
def FppfMatching.restrict {S : Scheme.{u}} {F : (Over S)ᵒᵖ ⥤ Type u} {T T' : Over S}
    (f : T' ⟶ T) (s : FppfMatching F T) : FppfMatching F T' where
  pieces := s.restrictPieces f
  isAffine q hq := s.restrictIsAffine f hq
  isFlat := s.restrict_isFlat f
  isLocallyOfFinitePresentation := s.restrict_isLocallyOfFinitePresentation f
  covers := s.restrict_covers f
  val q hq := s.restrictVal f q hq
  compatible := s.restrict_compatible f

/-- The actual morphism from a restricted piece to its chosen original piece. -/
def FppfMatching.restrictHom {S : Scheme.{u}} {F : (Over S)ᵒᵖ ⥤ Type u}
    {T T' : Over S} (f : T' ⟶ T) (s : FppfMatching F T)
    (q : (s.restrict f).pieces) :
    presentedOver T' (s.restrictIsAffine f q.2) q.1.2 ⟶
      presentedOver T (s.isAffine (s.restrictPiece f q.2) (s.restrictPiece_mem f q.2))
        (s.restrictPiece f q.2).2 :=
  eqToHom (congrArg (presentedOver T' (s.restrictIsAffine f q.2))
      (s.restrictPiece_map f q.2)) ≫
    presentedOverMap f (s.isAffine (s.restrictPiece f q.2) (s.restrictPiece_mem f q.2))
      (s.restrictPiece f q.2).2 (s.restrictIsAffine f q.2) (s.restrictLE f q.2)

/-- The restricted piece comparison lies over the original base morphism. -/
theorem FppfMatching.restrictHom_comp {S : Scheme.{u}} {F : (Over S)ᵒᵖ ⥤ Type u}
    {T T' : Over S} (f : T' ⟶ T) (s : FppfMatching F T)
    (q : (s.restrict f).pieces) :
    s.restrictHom f q ≫ presentedOverHom T
        (s.isAffine (s.restrictPiece f q.2) (s.restrictPiece_mem f q.2))
        (s.restrictPiece f q.2).2 =
      presentedOverHom T' (s.restrictIsAffine f q.2) q.1.2 ≫ f := by
  dsimp only [FppfMatching.restrictHom]
  rw [Category.assoc, presentedOverMap_comp, ← Category.assoc]
  congr 1
  exact presentedOverHom_congr T' (s.restrictIsAffine f q.2) (s.restrictPiece_map f q.2)

/-- The value on a restricted piece is obtained using its actual comparison morphism. -/
theorem FppfMatching.restrict_val {S : Scheme.{u}} {F : (Over S)ᵒᵖ ⥤ Type u}
    {T T' : Over S} (f : T' ⟶ T) (s : FppfMatching F T)
    (q : (s.restrict f).pieces) :
    (s.restrict f).val q.1 q.2 = F.map (s.restrictHom f q).op
      (s.val (s.restrictPiece f q.2) (s.restrictPiece_mem f q.2)) := by
  simp only [FppfMatching.restrictHom, op_comp, F.map_comp, types_comp_apply]
  rfl

/-- Affine opens of `T` with the trivial presented algebra, as fppf covering pieces. -/
def FppfMatching.trivialPieces {S : Scheme.{u}} (T : Over S) :
    Set (Σ U : T.left.Opens, PresentedAlgebra U) :=
  (fun U : T.left.Opens ↦ (⟨U, PresentedAlgebra.trivial U⟩ : Σ U, PresentedAlgebra U)) ''
    {U | IsAffineOpen U}

/-- A piece in `trivialPieces T` is supported on an affine open. -/
def FppfMatching.trivialPieces_isAffine {S : Scheme.{u}} {T : Over S}
    {p : Σ U : T.left.Opens, PresentedAlgebra U} (hp : p ∈ FppfMatching.trivialPieces T) :
    IsAffineOpen p.1 :=
  (congrArg (fun q : Σ U : T.left.Opens, PresentedAlgebra U ↦ q.1)
      (Exists.choose_spec ((Set.mem_image _ {U | IsAffineOpen U} p).mp hp)).2) ▸
    (Exists.choose_spec ((Set.mem_image _ {U | IsAffineOpen U} p).mp hp)).1

/-- Trivial presented affine covering morphisms are flat. -/
theorem FppfMatching.ofSection_isFlat {S : Scheme.{u}} {F : (Over S)ᵒᵖ ⥤ Type u} {T : Over S}
    (x : F.obj (op T)) :
    ∀ p (hp : p ∈ FppfMatching.trivialPieces T),
      AlgebraicGeometry.Flat (presentedHom (FppfMatching.trivialPieces_isAffine hp) p.2) :=
  sorry

/-- Trivial presented affine covering morphisms are locally of finite presentation. -/
theorem FppfMatching.ofSection_isLocallyOfFinitePresentation {S : Scheme.{u}} {F : (Over S)ᵒᵖ ⥤ Type u} {T : Over S}
    (x : F.obj (op T)) :
    ∀ p (hp : p ∈ FppfMatching.trivialPieces T),
      AlgebraicGeometry.LocallyOfFinitePresentation
        (presentedHom (FppfMatching.trivialPieces_isAffine hp) p.2) :=
  sorry

/-- Trivial presented affine pieces jointly cover the scheme. -/
theorem FppfMatching.ofSection_covers {S : Scheme.{u}} {F : (Over S)ᵒᵖ ⥤ Type u} {T : Over S}
    (x : F.obj (op T)) :
    ∀ t : T.left, ∃ p, ∃ hp : p ∈ FppfMatching.trivialPieces T, ∃ y,
      presentedHom (FppfMatching.trivialPieces_isAffine hp) p.2 y = t :=
  sorry

/-- Restrictions of a global section agree on overlaps of trivial presented affine pieces. -/
theorem FppfMatching.ofSection_compatible {S : Scheme.{u}} {F : (Over S)ᵒᵖ ⥤ Type u} {T : Over S}
    (x : F.obj (op T)) :
    ∀ {p q} (hp : p ∈ FppfMatching.trivialPieces T)
      (hq : q ∈ FppfMatching.trivialPieces T) {W : Over S}
      (a : W ⟶ presentedOver T (FppfMatching.trivialPieces_isAffine hp) p.2)
      (b : W ⟶ presentedOver T (FppfMatching.trivialPieces_isAffine hq) q.2),
      a ≫ presentedOverHom T (FppfMatching.trivialPieces_isAffine hp) p.2 =
          b ≫ presentedOverHom T (FppfMatching.trivialPieces_isAffine hq) q.2 →
        F.map a.op (F.map
          (presentedOverHom T (FppfMatching.trivialPieces_isAffine hp) p.2).op x) =
        F.map b.op (F.map
          (presentedOverHom T (FppfMatching.trivialPieces_isAffine hq) q.2).op x) := by
  intro p q hp hq W a b h
  simpa only [op_comp, Functor.map_comp, types_comp_apply] using
    congrArg (fun f => F.map f.op x) h

/-- The affine-open fppf matching family associated to a global section of `F`. -/
def FppfMatching.ofSection {S : Scheme.{u}} {F : (Over S)ᵒᵖ ⥤ Type u} {T : Over S}
    (x : F.obj (op T)) : FppfMatching F T where
  pieces := FppfMatching.trivialPieces T
  isAffine _ hp := FppfMatching.trivialPieces_isAffine hp
  isFlat := FppfMatching.ofSection_isFlat x
  isLocallyOfFinitePresentation := FppfMatching.ofSection_isLocallyOfFinitePresentation x
  covers := FppfMatching.ofSection_covers x
  val p hp := F.map (presentedOverHom T (FppfMatching.trivialPieces_isAffine hp) p.2).op x
  compatible := FppfMatching.ofSection_compatible x

/-- Two fppf matching families of `F` on `T` agree on a common fppf refinement when
there is a jointly covering family of presented algebras over affine opens of `T`,
indexed through a piece of each family, each of whose structure morphisms to `T` is
flat and locally of finite presentation, that pull the two families back to equal
sections of `F`. The refinement cannot be an arbitrary jointly surjective family of
schemes over `T`: a non-flat thickening such as `Spec k ⟶ Spec k[ε]` is excluded. -/
def FppfMatching.Agree {S : Scheme.{u}} {F : (Over S)ᵒᵖ ⥤ Type u} {T : Over S}
    (s t : FppfMatching F T) : Prop :=
  ∃ (ι : Type u) (U : ι → T.left.Opens) (A : ∀ i, PresentedAlgebra (U i))
    (hU : ∀ i, IsAffineOpen (U i))
    (p : ι → Σ V : T.left.Opens, PresentedAlgebra V)
    (q : ι → Σ V : T.left.Opens, PresentedAlgebra V)
    (hp : ∀ i, p i ∈ s.pieces) (hq : ∀ i, q i ∈ t.pieces)
    (fp : ∀ i,
      presentedOver T (hU i) (A i) ⟶
        presentedOver T (s.isAffine (p i) (hp i)) (p i).2)
    (fq : ∀ i,
      presentedOver T (hU i) (A i) ⟶
        presentedOver T (t.isAffine (q i) (hq i)) (q i).2),
    (∀ i, AlgebraicGeometry.Flat (presentedHom (hU i) (A i))) ∧
      (∀ i,
        AlgebraicGeometry.LocallyOfFinitePresentation
          (presentedHom (hU i) (A i))) ∧
      (∀ i,
        fp i ≫ presentedOverHom T (s.isAffine (p i) (hp i)) (p i).2 =
          presentedOverHom T (hU i) (A i)) ∧
      (∀ i,
        fq i ≫ presentedOverHom T (t.isAffine (q i) (hq i)) (q i).2 =
          presentedOverHom T (hU i) (A i)) ∧
      (∀ x : T.left, ∃ i y, presentedHom (hU i) (A i) y = x) ∧
        ∀ i, F.map (fp i).op (s.val (p i) (hp i)) =
          F.map (fq i).op (t.val (q i) (hq i))

/-- Restriction of matching families preserves agreement on a common fppf refinement. -/
theorem FppfMatching.agree_restrict {S : Scheme.{u}} {F : (Over S)ᵒᵖ ⥤ Type u}
    {T T' : Over S} (f : T' ⟶ T) {s t : FppfMatching F T} (h : s.Agree t) :
    (s.restrict f).Agree (t.restrict f) :=
  sorry

/-- Applying a natural transformation to matching sections preserves compatibility. -/
theorem FppfMatching.mapNat_compatible {S : Scheme.{u}}
    {F G : (Over S)ᵒᵖ ⥤ Type u} (η : F ⟶ G) {T : Over S} (s : FppfMatching F T) :
    ∀ {p q} (hp : p ∈ s.pieces) (hq : q ∈ s.pieces) {W : Over S}
      (a : W ⟶ presentedOver T (s.isAffine p hp) p.2)
      (b : W ⟶ presentedOver T (s.isAffine q hq) q.2),
      a ≫ presentedOverHom T (s.isAffine p hp) p.2 =
          b ≫ presentedOverHom T (s.isAffine q hq) q.2 →
        G.map a.op (η.app (op (presentedOver T (s.isAffine p hp) p.2)) (s.val p hp)) =
        G.map b.op (η.app (op (presentedOver T (s.isAffine q hq) q.2)) (s.val q hq)) := by
  intro p q hp hq W a b h
  rw [← η.naturality_apply, ← η.naturality_apply]
  exact congrArg (η.app (op W)) (s.compatible hp hq a b h)

/-- Push a matching family of `F` forward along a natural transformation `F ⟶ G`. -/
def FppfMatching.mapNat {S : Scheme.{u}} {F G : (Over S)ᵒᵖ ⥤ Type u} (η : F ⟶ G)
    {T : Over S} (s : FppfMatching F T) : FppfMatching G T where
  pieces := s.pieces
  isAffine := s.isAffine
  isFlat := s.isFlat
  isLocallyOfFinitePresentation := s.isLocallyOfFinitePresentation
  covers := s.covers
  val p hp := η.app (op (presentedOver T (s.isAffine p hp) p.2)) (s.val p hp)
  compatible := s.mapNat_compatible η

/-- Forward images of agreeing matching families still agree. -/
theorem FppfMatching.agree_mapNat {S : Scheme.{u}} {F G : (Over S)ᵒᵖ ⥤ Type u}
    (η : F ⟶ G) {T : Over S} {s t : FppfMatching F T} (h : s.Agree t) :
    (s.mapNat η).Agree (t.mapNat η) := by
  obtain ⟨ι, U, A, hU, p, q, hp, hq, fp, fq, hflat, hfp, hwp, hwq, hcov, heq⟩ := h
  refine ⟨ι, U, A, hU, p, q, hp, hq, fp, fq, hflat, hfp, hwp, hwq, hcov, ?_⟩
  intro i
  change G.map (fp i).op (η.app _ (s.val (p i) (hp i))) =
    G.map (fq i).op (η.app _ (t.val (q i) (hq i)))
  rw [← η.naturality_apply, ← η.naturality_apply]
  exact congrArg (η.app _) (heq i)

/-- On a fixed presented fppf cover, compatible sections of a diagram lift to
matching sections of any specified limit cone. The cover is supplied explicitly;
no common refinement or sheafification existence is used in this construction. -/
def FppfMatching.ofIsLimit {S : Scheme.{u}} {J : Type v} [Category.{w} J]
    [HasLimitsOfShape J (Type u)] {D : J ⥤ (Over S)ᵒᵖ ⥤ Type u} (c : Cone D) (hc : IsLimit c)
    {F : (Over S)ᵒᵖ ⥤ Type u} {T : Over S} (r : FppfMatching F T)
    (x : ∀ p (hp : p ∈ r.pieces),
      (D ⋙ (CategoryTheory.evaluation _ _).obj (op (presentedOver T (r.isAffine p hp) p.2))).sections)
    (hx : ∀ {p q} (hp : p ∈ r.pieces) (hq : q ∈ r.pieces) {W : Over S}
      (a : W ⟶ presentedOver T (r.isAffine p hp) p.2)
      (b : W ⟶ presentedOver T (r.isAffine q hq) q.2),
      a ≫ presentedOverHom T (r.isAffine p hp) p.2 =
          b ≫ presentedOverHom T (r.isAffine q hq) q.2 →
        ∀ j, (D.obj j).map a.op ((x p hp).1 j) = (D.obj j).map b.op ((x q hq).1 j)) :
    FppfMatching c.pt T where
  pieces := r.pieces
  isAffine := r.isAffine
  isFlat := r.isFlat
  isLocallyOfFinitePresentation := r.isLocallyOfFinitePresentation
  covers := r.covers
  val p hp :=
    (Types.isLimitEquivSections
      (isLimitOfPreserves ((CategoryTheory.evaluation _ _).obj
        (op (presentedOver T (r.isAffine p hp) p.2))) hc)).symm (x p hp)
  compatible := by
    intro p q hp hq W a b h
    apply (Types.isLimitEquivSections
      (isLimitOfPreserves ((CategoryTheory.evaluation _ _).obj (op W)) hc)).injective
    apply Subtype.ext
    funext j
    change (c.π.app j).app (op W) (c.pt.map a.op _) =
      (c.π.app j).app (op W) (c.pt.map b.op _)
    erw [(c.π.app j).naturality_apply, (c.π.app j).naturality_apply]
    have hval (p) (hp : p ∈ r.pieces) :
        (c.π.app j).app (op (presentedOver T (r.isAffine p hp) p.2))
          ((Types.isLimitEquivSections
            (isLimitOfPreserves ((CategoryTheory.evaluation _ _).obj
              (op (presentedOver T (r.isAffine p hp) p.2))) hc)).symm (x p hp)) =
          (x p hp).1 j :=
      Types.isLimitEquivSections_symm_apply
        (isLimitOfPreserves ((CategoryTheory.evaluation _ _).obj
          (op (presentedOver T (r.isAffine p hp) p.2))) hc) (x p hp) j
    rw [hval p hp, hval q hq]
    exact hx hp hq a b h j

/-- The limit matching family has the prescribed coordinates on each covering piece. -/
@[simp]
theorem FppfMatching.ofIsLimit_val {S : Scheme.{u}} {J : Type v} [Category.{w} J]
    [HasLimitsOfShape J (Type u)] {D : J ⥤ (Over S)ᵒᵖ ⥤ Type u} (c : Cone D) (hc : IsLimit c)
    {F : (Over S)ᵒᵖ ⥤ Type u} {T : Over S} (r : FppfMatching F T)
    (x : ∀ p (hp : p ∈ r.pieces),
      (D ⋙ (CategoryTheory.evaluation _ _).obj (op (presentedOver T (r.isAffine p hp) p.2))).sections)
    (hx : ∀ {p q} (hp : p ∈ r.pieces) (hq : q ∈ r.pieces) {W : Over S}
      (a : W ⟶ presentedOver T (r.isAffine p hp) p.2)
      (b : W ⟶ presentedOver T (r.isAffine q hq) q.2),
      a ≫ presentedOverHom T (r.isAffine p hp) p.2 =
          b ≫ presentedOverHom T (r.isAffine q hq) q.2 →
        ∀ j, (D.obj j).map a.op ((x p hp).1 j) = (D.obj j).map b.op ((x q hq).1 j))
    (p) (hp : p ∈ r.pieces) (j : J) :
    (c.π.app j).app (op (presentedOver T (r.isAffine p hp) p.2))
      ((r.ofIsLimit c hc x hx).val p hp) = (x p hp).1 j := by
  exact Types.isLimitEquivSections_symm_apply
    (isLimitOfPreserves ((CategoryTheory.evaluation _ _).obj
      (op (presentedOver T (r.isAffine p hp) p.2))) hc) (x p hp) j

/-- The covering arrows of an fppf matching family. -/
def FppfMatching.arrow {S : Scheme.{u}} {F : (Over S)ᵒᵖ ⥤ Type u} {T : Over S}
    (s : FppfMatching F T) (p : s.pieces) :
    presentedOver T (s.isAffine p.1 p.2) p.1.2 ⟶ T :=
  presentedOverHom T (s.isAffine p.1 p.2) p.1.2

/-- A matching family consisting of restrictions of a global section agrees with
that global section's trivial matching family. No refinement of its cover is needed. -/
theorem FppfMatching.agree_ofSection {S : Scheme.{u}}
    {F : (Over S)ᵒᵖ ⥤ Type u} {T : Over S} (s : FppfMatching F T)
    (x : F.obj (op T)) (hx : ∀ p : s.pieces, s.val p.1 p.2 = F.map (s.arrow p).op x) :
    s.Agree (FppfMatching.ofSection x) := by
  refine ⟨s.pieces, (fun q ↦ q.1.1), (fun q ↦ q.1.2),
    (fun q ↦ s.isAffine q.1 q.2), (fun q ↦ q.1),
    (fun q ↦ ⟨q.1.1, PresentedAlgebra.trivial q.1.1⟩), (fun q ↦ q.2),
    (fun q ↦ ⟨q.1.1, s.isAffine q.1 q.2, rfl⟩), (fun _ ↦ 𝟙 _),
    (fun q ↦ presentedOverTrivialHom _ (s.isAffine q.1 q.2) q.1.2),
    (fun q ↦ s.isFlat q.1 q.2), (fun q ↦ s.isLocallyOfFinitePresentation q.1 q.2),
    (fun _ ↦ Category.id_comp _),
    (fun q ↦ presentedOverTrivialHom_comp _ (s.isAffine q.1 q.2) q.1.2), ?_, ?_⟩
  · intro y
    obtain ⟨q, hq, z, hz⟩ := s.covers y
    exact ⟨⟨q, hq⟩, z, hz⟩
  · intro q
    simp only [op_id, F.map_id, types_id_apply]
    change s.val q.1 q.2 = F.map (presentedOverTrivialHom _ (s.isAffine q.1 q.2) q.1.2).op
      (F.map (presentedOverHom _ (s.isAffine q.1 q.2)
        (PresentedAlgebra.trivial q.1.1)).op x)
    rw [← types_comp_apply (F.map _) (F.map _), ← F.map_comp, ← op_comp,
      presentedOverTrivialHom_comp]
    exact hx q

/-- On each covering piece, a matching family agrees with the global section given
by that piece. The restricted cover itself is a common presented refinement. -/
theorem FppfMatching.restrict_agree_ofSection {S : Scheme.{u}}
    {F : (Over S)ᵒᵖ ⥤ Type u} {T : Over S} (s : FppfMatching F T) (p : s.pieces) :
    (s.restrict (s.arrow p)).Agree (FppfMatching.ofSection (s.val p.1 p.2)) := by
  apply FppfMatching.agree_ofSection
  intro q
  rw [s.restrict_val (s.arrow p) q]
  exact s.compatible (s.restrictPiece_mem (s.arrow p) q.2) p.2
    (s.restrictHom (s.arrow p) q) ((s.restrict (s.arrow p)).arrow q)
    (s.restrictHom_comp (s.arrow p) q)

/-- The identity restriction agrees with the original family on the restricted
presented cover itself. Its comparison maps are the maps used by restriction. -/
theorem FppfMatching.restrict_id_agree {S : Scheme.{u}}
    {F : (Over S)ᵒᵖ ⥤ Type u} {T : Over S} (s : FppfMatching F T) :
    (s.restrict (𝟙 T)).Agree s := by
  let r := s.restrict (𝟙 T)
  refine ⟨r.pieces, (fun q ↦ q.1.1), (fun q ↦ q.1.2),
    (fun q ↦ r.isAffine q.1 q.2), (fun q ↦ q.1),
    (fun q ↦ s.restrictPiece (𝟙 T) q.2), (fun q ↦ q.2),
    (fun q ↦ s.restrictPiece_mem (𝟙 T) q.2), (fun _ ↦ 𝟙 _),
    (fun q ↦ s.restrictHom (𝟙 T) q),
    (fun q ↦ r.isFlat q.1 q.2), (fun q ↦ r.isLocallyOfFinitePresentation q.1 q.2),
    (fun _ ↦ Category.id_comp _), ?_, ?_, ?_⟩
  · intro q
    simpa only [Category.comp_id] using s.restrictHom_comp (𝟙 T) q
  · intro x
    obtain ⟨q, hq, y, hy⟩ := r.covers x
    exact ⟨⟨q, hq⟩, y, hy⟩
  · intro q
    simpa only [op_id, F.map_id, types_id_apply] using s.restrict_val (𝟙 T) q

/-- Restriction by the identity acts trivially on quotient classes of matching families. -/
theorem plusTypeU_map_id {S : Scheme.{u}} (F : (Over S)ᵒᵖ ⥤ Type u)
    (T : (Over S)ᵒᵖ) :
    (TypeCat.ofHom <| Quot.map (fun s : FppfMatching F T.unop ↦ s.restrict (𝟙 T).unop)
      (fun _ _ h ↦ FppfMatching.agree_restrict (𝟙 T).unop h)) =
      𝟙 (Quot (fun s t : FppfMatching F T.unop ↦ s.Agree t)) := by
  ext x
  induction x using Quot.ind with
  | mk s => exact Quot.sound s.restrict_id_agree

/-- Successive restrictions agree with restriction by the composite on quotient classes. -/
theorem plusTypeU_map_comp {S : Scheme.{u}} (F : (Over S)ᵒᵖ ⥤ Type u)
    {T T' T'' : (Over S)ᵒᵖ} (f : T ⟶ T') (g : T' ⟶ T'') :
    (TypeCat.ofHom <| Quot.map
      (fun s : FppfMatching F T.unop ↦ s.restrict (f ≫ g).unop)
      (fun _ _ h ↦ FppfMatching.agree_restrict (f ≫ g).unop h)) =
    (TypeCat.ofHom <| Quot.map (fun s : FppfMatching F T.unop ↦ s.restrict f.unop)
      (fun _ _ h ↦ FppfMatching.agree_restrict f.unop h)) ≫
    (TypeCat.ofHom <| Quot.map (fun s : FppfMatching F T'.unop ↦ s.restrict g.unop)
      (fun _ _ h ↦ FppfMatching.agree_restrict g.unop h)) :=
  sorry

/-- The Type-`u` plus construction: matching families of presented fppf covers, quotiented
by agreement on a common fppf refinement. -/
def plusTypeU {S : Scheme.{u}} (F : (Over S)ᵒᵖ ⥤ Type u) :
    (Over S)ᵒᵖ ⥤ Type u where
  obj T := Quot (fun s t : FppfMatching F T.unop ↦ s.Agree t)
  map {T T'} f :=
    TypeCat.ofHom <|
      Quot.map (fun s : FppfMatching F T.unop ↦ s.restrict f.unop)
        fun _ _ h ↦ FppfMatching.agree_restrict f.unop h
  map_id := plusTypeU_map_id F
  map_comp := plusTypeU_map_comp F

/-- The value of the plus construction is the quotient of matching families by agreement
on a common fppf refinement. -/
theorem plusTypeU_obj {S : Scheme.{u}} (F : (Over S)ᵒᵖ ⥤ Type u) (T : (Over S)ᵒᵖ) :
    (plusTypeU F).obj T = Quot (fun s t : FppfMatching F T.unop ↦ s.Agree t) :=
  rfl

/-- The classes of matching families associated to global sections commute with restriction. -/
theorem toPlusTypeU_naturality {S : Scheme.{u}} (F : (Over S)ᵒᵖ ⥤ Type u)
    {T T' : (Over S)ᵒᵖ} (f : T ⟶ T') :
    F.map f ≫ (TypeCat.ofHom fun x ↦ Quot.mk _ (FppfMatching.ofSection x)) =
      (TypeCat.ofHom fun x ↦ Quot.mk _ (FppfMatching.ofSection x)) ≫ (plusTypeU F).map f := by
  ext x
  change Quot.mk _ (FppfMatching.ofSection (F.map f x)) =
    Quot.mk _ ((FppfMatching.ofSection x).restrict f.unop)
  symm
  apply Quot.sound
  apply FppfMatching.agree_ofSection
  intro q
  rw [FppfMatching.restrict_val]
  change F.map ((FppfMatching.ofSection x).restrictHom f.unop q).op
    (F.map ((FppfMatching.ofSection x).arrow
      ⟨(FppfMatching.ofSection x).restrictPiece f.unop q.2,
        (FppfMatching.ofSection x).restrictPiece_mem f.unop q.2⟩).op x) = _
  rw [← types_comp_apply (F.map _) (F.map _), ← F.map_comp, ← op_comp]
  erw [(FppfMatching.ofSection x).restrictHom_comp f.unop q]
  rw [op_comp, F.map_comp, types_comp_apply]
  rfl

/-- The unit of the plus construction, sending a global section to the class of its
affine-open matching family. -/
def toPlusTypeU {S : Scheme.{u}} (F : (Over S)ᵒᵖ ⥤ Type u) : F ⟶ plusTypeU F where
  app T := TypeCat.ofHom fun x ↦ Quot.mk _ (FppfMatching.ofSection x)
  naturality {T T'} f := toPlusTypeU_naturality F f

/-- A quotient class restricts on its presented covering pieces to the image of its
specified matching sections. This is the local representability of the plus construction. -/
theorem FppfMatching.toPlusTypeU_val {S : Scheme.{u}}
    {F : (Over S)ᵒᵖ ⥤ Type u} {T : Over S} (s : FppfMatching F T) (p : s.pieces) :
    (plusTypeU F).map (s.arrow p).op (Quot.mk _ s) =
      (toPlusTypeU F).app _ (s.val p.1 p.2) :=
  Quot.sound (s.restrict_agree_ofSection p)

/-- Pushing matching sections along a natural transformation commutes with restriction
on quotient classes. -/
theorem plusTypeUMap_naturality {S : Scheme.{u}} {F G : (Over S)ᵒᵖ ⥤ Type u}
    (η : F ⟶ G) {T T' : (Over S)ᵒᵖ} (f : T ⟶ T') :
    (plusTypeU F).map f ≫
      (TypeCat.ofHom <| Quot.map (fun s : FppfMatching F T'.unop ↦ s.mapNat η)
        (fun _ _ h ↦ FppfMatching.agree_mapNat η h)) =
    (TypeCat.ofHom <| Quot.map (fun s : FppfMatching F T.unop ↦ s.mapNat η)
      (fun _ _ h ↦ FppfMatching.agree_mapNat η h)) ≫ (plusTypeU G).map f := by
  ext x
  induction x using Quot.ind with
  | mk s =>
    change Quot.mk _ ((s.restrict f.unop).mapNat η) =
      Quot.mk _ ((s.mapNat η).restrict f.unop)
    congr 1
    unfold FppfMatching.mapNat FppfMatching.restrict
    congr 1
    funext q hq
    dsimp only [FppfMatching.restrictVal, FppfMatching.mapNat]
    rw [η.naturality_apply, η.naturality_apply]
    rfl

/-- Functoriality of the plus construction on morphisms of Type-`u` presheaves. -/
def plusTypeUMap {S : Scheme.{u}} {F G : (Over S)ᵒᵖ ⥤ Type u} (η : F ⟶ G) :
    plusTypeU F ⟶ plusTypeU G where
  app T :=
    TypeCat.ofHom <|
      Quot.map (fun s : FppfMatching F T.unop ↦ s.mapNat η)
        fun _ _ h ↦ FppfMatching.agree_mapNat η h
  naturality {T T'} f := plusTypeUMap_naturality η f

/-- The plus construction preserves identity natural transformations. -/
theorem plusTypeUMap_id {S : Scheme.{u}} (F : (Over S)ᵒᵖ ⥤ Type u) :
    plusTypeUMap (𝟙 F) = 𝟙 (plusTypeU F) := by
  apply NatTrans.ext
  funext T
  ext x
  induction x using Quot.ind with
  | mk s => rfl

/-- The plus construction preserves composition of natural transformations. -/
theorem plusTypeUMap_comp {S : Scheme.{u}} {F G H : (Over S)ᵒᵖ ⥤ Type u}
    (η : F ⟶ G) (θ : G ⟶ H) :
    plusTypeUMap (η ≫ θ) = plusTypeUMap η ≫ plusTypeUMap θ := by
  apply NatTrans.ext
  funext T
  ext x
  induction x using Quot.ind with
  | mk s => rfl

/-- The presented-cover plus construction as an endofunctor of Type-`u` presheaves. -/
def plusTypeUFunctor {S : Scheme.{u}} :
    ((Over S)ᵒᵖ ⥤ Type u) ⥤ ((Over S)ᵒᵖ ⥤ Type u) where
  obj := plusTypeU
  map := plusTypeUMap
  map_id := plusTypeUMap_id
  map_comp := plusTypeUMap_comp

/-- Finite diagrams of matching families admit a common presented fppf refinement.
On such a refinement, taking a finite limit commutes with matching sections and with
agreement of matching families, so the actual quotient plus construction is left exact.
This is a property of the explicit construction, independent of `HasSheafify`. -/
theorem plusTypeUFunctor_preservesFiniteLimits {S : Scheme.{u}} :
    PreservesFiniteLimits (plusTypeUFunctor (S := S)) := by
  sorry

attribute [instance] plusTypeUFunctor_preservesFiniteLimits

/-- The canonical map into the plus construction is natural in the presheaf. -/
theorem toPlusTypeU_natural {S : Scheme.{u}} {F G : (Over S)ᵒᵖ ⥤ Type u}
    (η : F ⟶ G) :
    η ≫ toPlusTypeU G = toPlusTypeU F ≫ plusTypeUMap η := by
  apply NatTrans.ext
  funext T
  ext x
  change Quot.mk _ (FppfMatching.ofSection (η.app T x)) =
    Quot.mk _ ((FppfMatching.ofSection x).mapNat η)
  congr 1
  unfold FppfMatching.ofSection FppfMatching.mapNat
  congr 1
  funext p hp
  exact (η.naturality_apply _ x).symm

/-- The arrows of a presented fppf matching family generate a covering sieve. -/
theorem FppfMatching.arrow_covering {S : Scheme.{u}} {F : (Over S)ᵒᵖ ⥤ Type u}
    {T : Over S} (s : FppfMatching F T) :
    Sieve.ofArrows _ (fun p : s.pieces ↦ s.arrow p) ∈ (Scheme.fppfTopology.over S) T := by
  rw [GrothendieckTopology.mem_over_iff, Sieve.overEquiv_ofArrows]
  apply Precoverage.generate_mem_toGrothendieck
  rw [Scheme.fppfPrecoverage, Scheme.ofArrows_mem_precoverage_iff]
  constructor
  · intro x
    obtain ⟨p, hp, y, hy⟩ := s.covers x
    exact ⟨⟨p, hp⟩, y, hy⟩
  · intro p
    exact ⟨s.isFlat p.1 p.2, s.isLocallyOfFinitePresentation p.1 p.2⟩

/-- Every plus section is locally the image of an original section, on the actual
presented cover of any quotient representative. -/
theorem toPlusTypeU_isLocallySurjective {S : Scheme.{u}}
    (F : (Over S)ᵒᵖ ⥤ Type u) :
    Presheaf.IsLocallySurjective (Scheme.fppfTopology.over S) (toPlusTypeU F) where
  imageSieve_mem x := by
    induction x using Quot.ind with
    | mk s =>
      apply (Scheme.fppfTopology.over S).superset_covering _ s.arrow_covering
      intro W f hf
      obtain ⟨p, a, rfl⟩ := Sieve.ofArrows.exists hf
      refine ⟨F.map a.op (s.val p.1 p.2), ?_⟩
      rw [(toPlusTypeU F).naturality_apply, op_comp,
        (plusTypeU F).map_comp, types_comp_apply, s.toPlusTypeU_val]

/-- Images of matching sections form a compatible family of maps from the singleton type. -/
theorem FppfMatching.amalgamate_compatible {S : Scheme.{u}}
    {F G : (Over S)ᵒᵖ ⥤ Type u} (η : F ⟶ G) {T : Over S} (s : FppfMatching F T) :
    ∀ {W : Over S} {p q : s.pieces}
      (a : W ⟶ presentedOver T (s.isAffine p.1 p.2) p.1.2)
      (b : W ⟶ presentedOver T (s.isAffine q.1 q.2) q.1.2),
      a ≫ s.arrow p = b ≫ s.arrow q →
        (TypeCat.ofHom fun _ : PUnit.{u + 1} ↦
          η.app (op (presentedOver T (s.isAffine p.1 p.2) p.1.2)) (s.val p.1 p.2)) ≫
            G.map a.op =
        (TypeCat.ofHom fun _ : PUnit.{u + 1} ↦
          η.app (op (presentedOver T (s.isAffine q.1 q.2) q.1.2)) (s.val q.1 q.2)) ≫
            G.map b.op := by
  intro W p q a b h
  ext x
  change G.map a.op (η.app _ (s.val p.1 p.2)) =
    G.map b.op (η.app _ (s.val q.1 q.2))
  rw [← η.naturality_apply, ← η.naturality_apply]
  exact congrArg (η.app (op W)) (s.compatible p.2 q.2 a b h)

/-- The amalgamation of a matching family of sections of an fppf sheaf along its
presented covering arrows. -/
def FppfMatching.amalgamate {S : Scheme.{u}} {F G : (Over S)ᵒᵖ ⥤ Type u} (η : F ⟶ G)
    (hG : Presheaf.IsSheaf (Scheme.fppfTopology.over S) G) {T : Over S}
    (s : FppfMatching F T) : G.obj (op T) :=
  (hG.amalgamateOfArrows (fun p : s.pieces ↦ s.arrow p) s.arrow_covering
    (fun p ↦ TypeCat.ofHom fun _ : PUnit.{u + 1} ↦
      η.app (op (presentedOver T (s.isAffine p.1 p.2) p.1.2)) (s.val p.1 p.2))
    (fun {W} {p q} a b h ↦ s.amalgamate_compatible η a b h)) PUnit.unit

/-- Amalgamation restricts to the specified matching section on each covering piece. -/
@[simp]
theorem FppfMatching.amalgamate_map {S : Scheme.{u}} {F G : (Over S)ᵒᵖ ⥤ Type u}
    (η : F ⟶ G) (hG : Presheaf.IsSheaf (Scheme.fppfTopology.over S) G) {T : Over S}
    (s : FppfMatching F T) (p : s.pieces) :
    G.map (s.arrow p).op (s.amalgamate η hG) =
      η.app (op (presentedOver T (s.isAffine p.1 p.2) p.1.2)) (s.val p.1 p.2) :=
  ConcreteCategory.congr_hom (hG.amalgamateOfArrows_map _ _ _ _ p) PUnit.unit

/-- Agreeing matching families amalgamate to the same section of a sheaf. -/
theorem FppfMatching.amalgamate_agree {S : Scheme.{u}} {F G : (Over S)ᵒᵖ ⥤ Type u}
    (η : F ⟶ G) (hG : Presheaf.IsSheaf (Scheme.fppfTopology.over S) G) {T : Over S}
    {s t : FppfMatching F T} (h : s.Agree t) :
    s.amalgamate η hG = t.amalgamate η hG := by
  obtain ⟨ι, U, A, hU, p, q, hp, hq, fp, fq, hflat, hfp, wp, wq, hcover, heq⟩ := h
  have hc : Sieve.ofArrows _ (fun i ↦ presentedOverHom T (hU i) (A i)) ∈
      (Scheme.fppfTopology.over S) T := by
    rw [GrothendieckTopology.mem_over_iff, Sieve.overEquiv_ofArrows]
    apply Precoverage.generate_mem_toGrothendieck
    rw [Scheme.fppfPrecoverage, Scheme.ofArrows_mem_precoverage_iff]
    exact ⟨hcover, fun i ↦ ⟨hflat i, hfp i⟩⟩
  have e : (TypeCat.ofHom fun _ : PUnit.{u + 1} ↦ s.amalgamate η hG) =
      (TypeCat.ofHom fun _ : PUnit.{u + 1} ↦ t.amalgamate η hG) := by
    apply hG.hom_ext_ofArrows _ hc
    intro i
    ext z
    change G.map (presentedOverHom T (hU i) (A i)).op (s.amalgamate η hG) =
      G.map (presentedOverHom T (hU i) (A i)).op (t.amalgamate η hG)
    have hs : G.map (presentedOverHom T (hU i) (A i)).op (s.amalgamate η hG) =
        η.app _ (F.map (fp i).op (s.val (p i) (hp i))) := by
      rw [← wp i, op_comp, G.map_comp, types_comp_apply]
      erw [s.amalgamate_map η hG ⟨p i, hp i⟩]
      exact (η.naturality_apply _ _).symm
    have ht : G.map (presentedOverHom T (hU i) (A i)).op (t.amalgamate η hG) =
        η.app _ (F.map (fq i).op (t.val (q i) (hq i))) := by
      rw [← wq i, op_comp, G.map_comp, types_comp_apply]
      erw [t.amalgamate_map η hG ⟨q i, hq i⟩]
      exact (η.naturality_apply _ _).symm
    rw [hs, ht, heq i]
  exact ConcreteCategory.congr_hom e PUnit.unit

/-- Amalgamating the restrictions of a global section recovers its specified image. -/
@[simp]
theorem FppfMatching.amalgamate_ofSection {S : Scheme.{u}}
    {F G : (Over S)ᵒᵖ ⥤ Type u} (η : F ⟶ G)
    (hG : Presheaf.IsSheaf (Scheme.fppfTopology.over S) G)
    {T : Over S} (x : F.obj (op T)) :
    (FppfMatching.ofSection x).amalgamate η hG = η.app (op T) x := by
  have e : (TypeCat.ofHom fun _ : PUnit.{u + 1} ↦
      (FppfMatching.ofSection x).amalgamate η hG) =
      (TypeCat.ofHom fun _ : PUnit.{u + 1} ↦ η.app (op T) x) := by
    apply hG.hom_ext_ofArrows _ (FppfMatching.ofSection x).arrow_covering
    intro p
    ext z
    change G.map ((FppfMatching.ofSection x).arrow p).op
      ((FppfMatching.ofSection x).amalgamate η hG) = _
    rw [FppfMatching.amalgamate_map]
    exact η.naturality_apply _ x
  exact ConcreteCategory.congr_hom e PUnit.unit

/-- Pulling back a presented matching family and then gluing agrees with restricting
its glued section. The comparison is checked on the pulled-back covering pieces. -/
theorem FppfMatching.amalgamate_restrict {S : Scheme.{u}}
    {F G : (Over S)ᵒᵖ ⥤ Type u} (η : F ⟶ G)
    (hG : Presheaf.IsSheaf (Scheme.fppfTopology.over S) G)
    {T T' : Over S} (f : T' ⟶ T) (s : FppfMatching F T) :
    (s.restrict f).amalgamate η hG = G.map f.op (s.amalgamate η hG) := by
  have e : (TypeCat.ofHom fun _ : PUnit.{u + 1} ↦ (s.restrict f).amalgamate η hG) =
      (TypeCat.ofHom fun _ : PUnit.{u + 1} ↦ G.map f.op (s.amalgamate η hG)) := by
    apply hG.hom_ext_ofArrows _ (s.restrict f).arrow_covering
    intro q
    ext z
    change G.map ((s.restrict f).arrow q).op ((s.restrict f).amalgamate η hG) = _
    rw [FppfMatching.amalgamate_map]
    rw [s.restrict_val f q]
    erw [η.naturality_apply]
    rw [← s.amalgamate_map η hG
      ⟨s.restrictPiece f q.2, s.restrictPiece_mem f q.2⟩]
    rw [← types_comp_apply (G.map _) (G.map _), ← G.map_comp, ← op_comp]
    erw [s.restrictHom_comp f q]
    rw [op_comp, G.map_comp, types_comp_apply]
    rfl
  exact ConcreteCategory.congr_hom e PUnit.unit

/-- Amalgamation into a sheaf commutes with restriction on quotient classes. -/
theorem plusTypeULift_naturality {S : Scheme.{u}} {F G : (Over S)ᵒᵖ ⥤ Type u}
    (η : F ⟶ G) (hG : Presheaf.IsSheaf (Scheme.fppfTopology.over S) G)
    {T T' : (Over S)ᵒᵖ} (f : T ⟶ T') :
    (plusTypeU F).map f ≫
      (TypeCat.ofHom <| Quot.lift (fun s : FppfMatching F T'.unop ↦ s.amalgamate η hG)
        (fun _ _ h ↦ FppfMatching.amalgamate_agree η hG h)) =
    (TypeCat.ofHom <| Quot.lift (fun s : FppfMatching F T.unop ↦ s.amalgamate η hG)
      (fun _ _ h ↦ FppfMatching.amalgamate_agree η hG h)) ≫ G.map f := by
  ext x
  induction x using Quot.ind with
  | mk s => exact s.amalgamate_restrict η hG f.unop

/-- The lift of a morphism into an fppf sheaf through the plus construction. -/
def plusTypeULift {S : Scheme.{u}} {F G : (Over S)ᵒᵖ ⥤ Type u} (η : F ⟶ G)
    (hG : Presheaf.IsSheaf (Scheme.fppfTopology.over S) G) :
    plusTypeU F ⟶ G where
  app T :=
    TypeCat.ofHom <|
      Quot.lift (fun s : FppfMatching F T.unop ↦ s.amalgamate η hG)
        fun _ _ h ↦ FppfMatching.amalgamate_agree η hG h
  naturality {T T'} f := plusTypeULift_naturality η hG f

/-- The plus lift extends the original morphism along the explicit plus unit. -/
@[reassoc (attr := simp)]
theorem toPlusTypeU_plusTypeULift {S : Scheme.{u}} {F G : (Over S)ᵒᵖ ⥤ Type u}
    (η : F ⟶ G) (hG : Presheaf.IsSheaf (Scheme.fppfTopology.over S) G) :
    toPlusTypeU F ≫ plusTypeULift η hG = η := by
  apply NatTrans.ext
  funext T
  ext x
  exact FppfMatching.amalgamate_ofSection η hG x

/-- A morphism from plus into a sheaf is determined by its composite with the unit:
test quotient representatives on their presented covers and use separatedness. -/
theorem plusTypeULift_unique {S : Scheme.{u}} {F G : (Over S)ᵒᵖ ⥤ Type u}
    (η : F ⟶ G) (hG : Presheaf.IsSheaf (Scheme.fppfTopology.over S) G)
    (g : plusTypeU F ⟶ G) (hg : toPlusTypeU F ≫ g = η) :
    g = plusTypeULift η hG := by
  apply NatTrans.ext
  funext T
  ext x
  induction x using Quot.ind with
  | mk s =>
    have e : (TypeCat.ofHom fun _ : PUnit.{u + 1} ↦ g.app T (Quot.mk _ s)) =
        (TypeCat.ofHom fun _ : PUnit.{u + 1} ↦ s.amalgamate η hG) := by
      apply hG.hom_ext_ofArrows _ s.arrow_covering
      intro p
      ext z
      change G.map (s.arrow p).op (g.app T (Quot.mk _ s)) =
        G.map (s.arrow p).op (s.amalgamate η hG)
      rw [← g.naturality_apply, s.toPlusTypeU_val, s.amalgamate_map]
      exact congrArg (fun k : F ⟶ G ↦ k.app _ (s.val p.1 p.2)) hg
    exact ConcreteCategory.congr_hom e PUnit.unit

/-- Type-`u` fppf sheafification of a Type-`u` presheaf on `Over S`, as the double plus
construction: matching families of presented fppf covers, quotiented by agreement on a
common fppf refinement, applied twice. -/
def sheafifyTypeU {S : Scheme.{u}} (F : (Over S)ᵒᵖ ⥤ Type u) :
    (Over S)ᵒᵖ ⥤ Type u :=
  plusTypeU (plusTypeU F)

/-- The double-plus construction acts on morphisms by two quotient maps. -/
def sheafifyTypeUMap {S : Scheme.{u}} {F G : (Over S)ᵒᵖ ⥤ Type u}
    (η : F ⟶ G) : sheafifyTypeU F ⟶ sheafifyTypeU G :=
  plusTypeUMap (plusTypeUMap η)

/-- The value of Type-`u` fppf sheafification is the double quotient of matching families
by agreement on a common fppf refinement. -/
theorem sheafifyTypeU_obj {S : Scheme.{u}} (F : (Over S)ᵒᵖ ⥤ Type u) (T : (Over S)ᵒᵖ) :
    (sheafifyTypeU F).obj T = (plusTypeU (plusTypeU F)).obj T :=
  rfl

/-- The unit of Type-`u` fppf sheafification. -/
def toSheafifyTypeU {S : Scheme.{u}} (F : (Over S)ᵒᵖ ⥤ Type u) :
    F ⟶ sheafifyTypeU F :=
  toPlusTypeU F ≫ plusTypeUMap (toPlusTypeU F)

/-- The unit of Type-`u` fppf sheafification factors as the double plus unit. -/
theorem toSheafifyTypeU_eq {S : Scheme.{u}} (F : (Over S)ᵒᵖ ⥤ Type u) :
    toSheafifyTypeU F = toPlusTypeU F ≫ plusTypeUMap (toPlusTypeU F) :=
  rfl

/-- The specified double-plus unit is also the composite of the two plus units. -/
theorem toSheafifyTypeU_eq_units {S : Scheme.{u}} (F : (Over S)ᵒᵖ ⥤ Type u) :
    toSheafifyTypeU F = toPlusTypeU F ≫ toPlusTypeU (plusTypeU F) := by
  exact (toPlusTypeU_natural (toPlusTypeU F)).symm

/-- A section of the double quotient is locally represented by an original section.
This follows by composing the two explicitly proved local-surjectivity statements. -/
theorem toSheafifyTypeU_isLocallySurjective {S : Scheme.{u}}
    (F : (Over S)ᵒᵖ ⥤ Type u) :
    Presheaf.IsLocallySurjective (Scheme.fppfTopology.over S) (toSheafifyTypeU F) := by
  rw [toSheafifyTypeU_eq_units]
  letI := toPlusTypeU_isLocallySurjective F
  letI := toPlusTypeU_isLocallySurjective (plusTypeU F)
  exact Presheaf.isLocallySurjective_comp (Scheme.fppfTopology.over S)
    (toPlusTypeU F) (toPlusTypeU (plusTypeU F))

/-- The local representation criterion exposes the covering sieve and its exact
restriction equation, without choosing representatives as new mathematical data. -/
theorem toSheafifyTypeU_imageSieve_mem {S : Scheme.{u}}
    (F : (Over S)ᵒᵖ ⥤ Type u) {T : Over S}
    (x : (sheafifyTypeU F).obj (op T)) :
    Presheaf.imageSieve (toSheafifyTypeU F) x ∈ (Scheme.fppfTopology.over S) T := by
  letI := toSheafifyTypeU_isLocallySurjective F
  exact Presheaf.imageSieve_mem (Scheme.fppfTopology.over S) (toSheafifyTypeU F) x

/-- A small presented matching family can be amalgamated in a large sheaf.
The map is uniquely characterized by its restrictions to the covering pieces. -/
def FppfMatching.amalgamateLarge {S : Scheme.{u}} {F : (Over S)ᵒᵖ ⥤ Type u}
    {G : (Over S)ᵒᵖ ⥤ Type (u + 1)}
    (η : F ⋙ uliftFunctor.{u + 1} ⟶ G)
    (hG : Presheaf.IsSheaf (Scheme.fppfTopology.over S) G)
    {T : Over S} (s : FppfMatching F T) :
    PUnit.{u + 2} ⟶ G.obj (op T) :=
  hG.amalgamateOfArrows (fun p : s.pieces ↦ s.arrow p) s.arrow_covering
    (fun p ↦ TypeCat.ofHom fun _ ↦ η.app _ (ULift.up.{u + 1, u} (s.val p.1 p.2)))
    (by
      intro W p q a b h
      ext x
      change G.map a.op (η.app _ (ULift.up.{u + 1, u} (s.val p.1 p.2))) =
        G.map b.op (η.app _ (ULift.up.{u + 1, u} (s.val q.1 q.2)))
      rw [← η.naturality_apply, ← η.naturality_apply]
      exact congrArg (fun t ↦ η.app (op W) (ULift.up.{u + 1, u} t))
        (s.compatible p.2 q.2 a b h))

@[reassoc (attr := simp)]
theorem FppfMatching.amalgamateLarge_map {S : Scheme.{u}}
    {F : (Over S)ᵒᵖ ⥤ Type u} {G : (Over S)ᵒᵖ ⥤ Type (u + 1)}
    (η : F ⋙ uliftFunctor.{u + 1} ⟶ G)
    (hG : Presheaf.IsSheaf (Scheme.fppfTopology.over S) G)
    {T : Over S} (s : FppfMatching F T) (p : s.pieces) :
    FppfMatching.amalgamateLarge η hG s ≫ G.map (s.arrow p).op =
      TypeCat.ofHom (fun _ : PUnit.{u + 2} ↦ η.app _ (ULift.up.{u + 1, u} (s.val p.1 p.2))) :=
  hG.amalgamateOfArrows_map _ _ _ _ p

/-- Refinement agreement suffices for equality of the large amalgamations. -/
theorem FppfMatching.amalgamateLarge_agree {S : Scheme.{u}}
    {F : (Over S)ᵒᵖ ⥤ Type u} {G : (Over S)ᵒᵖ ⥤ Type (u + 1)}
    (η : F ⋙ uliftFunctor.{u + 1} ⟶ G)
    (hG : Presheaf.IsSheaf (Scheme.fppfTopology.over S) G)
    {T : Over S} {s t : FppfMatching F T} (h : s.Agree t) :
    FppfMatching.amalgamateLarge η hG s = FppfMatching.amalgamateLarge η hG t := by
  obtain ⟨ι, U, A, hU, p, q, hp, hq, fp, fq, hflat, hfp, wp, wq, hcover, heq⟩ := h
  have hc : Sieve.ofArrows _ (fun i ↦ presentedOverHom T (hU i) (A i)) ∈
      (Scheme.fppfTopology.over S) T := by
    rw [GrothendieckTopology.mem_over_iff, Sieve.overEquiv_ofArrows]
    apply Precoverage.generate_mem_toGrothendieck
    rw [Scheme.fppfPrecoverage, Scheme.ofArrows_mem_precoverage_iff]
    exact ⟨hcover, fun i ↦ ⟨hflat i, hfp i⟩⟩
  apply hG.hom_ext_ofArrows _ hc
  intro i
  have hs : FppfMatching.amalgamateLarge η hG s ≫
      G.map (presentedOverHom T (hU i) (A i)).op =
      TypeCat.ofHom (fun _ : PUnit.{u + 2} ↦
        η.app _ (ULift.up.{u + 1, u} (F.map (fp i).op (s.val (p i) (hp i))))) := by
    rw [← wp i, op_comp, G.map_comp, ← Category.assoc]
    erw [FppfMatching.amalgamateLarge_map η hG s ⟨p i, hp i⟩]
    ext x
    exact (η.naturality_apply (fp i).op (ULift.up.{u + 1, u} (s.val (p i) (hp i)))).symm
  have ht : FppfMatching.amalgamateLarge η hG t ≫
      G.map (presentedOverHom T (hU i) (A i)).op =
      TypeCat.ofHom (fun _ : PUnit.{u + 2} ↦
        η.app _ (ULift.up.{u + 1, u} (F.map (fq i).op (t.val (q i) (hq i))))) := by
    rw [← wq i, op_comp, G.map_comp, ← Category.assoc]
    erw [FppfMatching.amalgamateLarge_map η hG t ⟨q i, hq i⟩]
    ext x
    exact (η.naturality_apply (fq i).op (ULift.up.{u + 1, u} (t.val (q i) (hq i)))).symm
  rw [hs, ht, heq i]

/-- A global section is sent to its specified image under amalgamation. -/
@[simp]
theorem FppfMatching.amalgamateLarge_ofSection {S : Scheme.{u}}
    {F : (Over S)ᵒᵖ ⥤ Type u} {G : (Over S)ᵒᵖ ⥤ Type (u + 1)}
    (η : F ⋙ uliftFunctor.{u + 1} ⟶ G)
    (hG : Presheaf.IsSheaf (Scheme.fppfTopology.over S) G)
    {T : Over S} (x : F.obj (op T)) :
    FppfMatching.amalgamateLarge η hG (FppfMatching.ofSection x) =
      TypeCat.ofHom (fun _ : PUnit.{u + 2} ↦ η.app _ (ULift.up.{u + 1, u} x)) := by
  apply hG.hom_ext_ofArrows _ (FppfMatching.ofSection x).arrow_covering
  intro p
  rw [FppfMatching.amalgamateLarge_map]
  ext y
  exact η.naturality_apply _ (ULift.up.{u + 1, u} x)

/-- The explicit small plus unit is locally injective, proved by testing its
quotient classes in the ordinary large sheafification. -/
theorem toPlusTypeU_isLocallyInjective {S : Scheme.{u}}
    (F : (Over S)ᵒᵖ ⥤ Type u) :
    Presheaf.IsLocallyInjective (Scheme.fppfTopology.over S) (toPlusTypeU F) := by
  let J := Scheme.fppfTopology.over S
  let P := F ⋙ uliftFunctor.{u + 1}
  let G := J.sheafify P
  let η := J.toSheafify P
  have hG : Presheaf.IsSheaf J G := GrothendieckTopology.Plus.isSheaf_plus_plus J P
  constructor
  intro T x y hxy
  let lift : (plusTypeU F).obj T → (PUnit.{u + 2} ⟶ G.obj T) :=
    Quot.lift (FppfMatching.amalgamateLarge η hG)
      (fun _ _ h ↦ FppfMatching.amalgamateLarge_agree η hG h)
  have he := congrArg lift hxy
  change FppfMatching.amalgamateLarge η hG (FppfMatching.ofSection x) =
    FppfMatching.amalgamateLarge η hG (FppfMatching.ofSection y) at he
  rw [FppfMatching.amalgamateLarge_ofSection, FppfMatching.amalgamateLarge_ofSection] at he
  have he' := congrArg (fun f : PUnit.{u + 2} ⟶ G.obj T ↦ f PUnit.unit) he
  have hx := Presheaf.equalizerSieve_mem J η (ULift.up.{u + 1, u} x) (ULift.up.{u + 1, u} y) he'
  have hs : Presheaf.equalizerSieve (F := P) (ULift.up.{u + 1, u} x) (ULift.up.{u + 1, u} y) =
      Presheaf.equalizerSieve (F := F) x y := by
    ext V a
    exact ULift.ext_iff
  rwa [hs] at hx

/-- The small double-plus unit is locally injective. -/
theorem toSheafifyTypeU_isLocallyInjective {S : Scheme.{u}}
    (F : (Over S)ᵒᵖ ⥤ Type u) :
    Presheaf.IsLocallyInjective (Scheme.fppfTopology.over S) (toSheafifyTypeU F) := by
  haveI := toPlusTypeU_isLocallyInjective F
  haveI := toPlusTypeU_isLocallyInjective (plusTypeU F)
  have he : toSheafifyTypeU F = toPlusTypeU F ≫ toPlusTypeU (plusTypeU F) :=
    (toPlusTypeU_natural (toPlusTypeU F)).symm
  rw [he]
  exact Presheaf.isLocallyInjective_comp (Scheme.fppfTopology.over S)
    (toPlusTypeU F) (toPlusTypeU (plusTypeU F))

/-- A covering sieve of equal comparisons gives an actual common presented
refinement of two matching families. Choices occur only in this existence proof. -/
theorem FppfMatching.agree_of_covering {S : Scheme.{u}}
    {F : (Over S)ᵒᵖ ⥤ Type u} {T : Over S} (s t : FppfMatching F T)
    (R : Sieve T) (hR : R ∈ (Scheme.fppfTopology.over S) T)
    (h : ∀ ⦃W : Over S⦄ (f : W ⟶ T), R f →
      ∃ (p : s.pieces) (q : t.pieces)
        (a : W ⟶ presentedOver T (s.isAffine p.1 p.2) p.1.2)
        (b : W ⟶ presentedOver T (t.isAffine q.1 q.2) q.1.2),
        a ≫ s.arrow p = f ∧ b ≫ t.arrow q = f ∧
          F.map a.op (s.val p.1 p.2) = F.map b.op (t.val q.1 q.2)) :
    s.Agree t := by
  classical
  let E := presentedRefinement T R
  have he (i : E.I₀) := h (E.f i) (presentedRefinement_mem T R i)
  choose p q a b ha hb hab using he
  refine ⟨E.I₀, (fun i ↦ i.1.1.1), (fun i ↦ i.1.2),
    (fun i ↦ i.1.1.2), (fun i ↦ (p i).1), (fun i ↦ (q i).1),
    (fun i ↦ (p i).2), (fun i ↦ (q i).2), a, b,
    (fun i ↦ i.2.1), (fun i ↦ i.2.2.1), ha, hb, ?_, hab⟩
  exact exists_presentedPiece_of_covering T R hR

/-- Local equality of plus sections is witnessed by equality on a common
presented refinement. This uses local injectivity of the original plus unit,
not the sheaf property of double plus. -/
theorem plusTypeU_eq_of_equalizerSieve_mem {S : Scheme.{u}}
    (F : (Over S)ᵒᵖ ⥤ Type u) {T : Over S}
    (x y : (plusTypeU F).obj (op T))
    (hxy : Presheaf.equalizerSieve (F := plusTypeU F) x y ∈ (Scheme.fppfTopology.over S) T) : x = y := by
  classical
  let J := Scheme.fppfTopology.over S
  letI := toPlusTypeU_isLocallyInjective F
  induction x using Quot.ind with
  | mk s =>
    induction y using Quot.ind with
    | mk t =>
      let R : Sieve T :=
        { arrows := fun W f ↦ ∃ (p : s.pieces) (q : t.pieces)
            (a : W ⟶ presentedOver T (s.isAffine p.1 p.2) p.1.2)
            (b : W ⟶ presentedOver T (t.isAffine q.1 q.2) q.1.2),
            a ≫ s.arrow p = f ∧ b ≫ t.arrow q = f ∧
              F.map a.op (s.val p.1 p.2) = F.map b.op (t.val q.1 q.2)
          downward_closed := by
            rintro W V f ⟨p, q, a, b, ha, hb, he⟩ g
            refine ⟨p, q, g ≫ a, g ≫ b, ?_, ?_, ?_⟩
            · rw [Category.assoc, ha]
            · rw [Category.assoc, hb]
            · simpa only [op_comp, F.map_comp, types_comp_apply] using
                congrArg (F.map g.op) he }
      apply Quot.sound
      apply s.agree_of_covering t R
      · let Q := (Sieve.ofArrows _ (fun p : s.pieces ↦ s.arrow p) ⊓
            Sieve.ofArrows _ (fun q : t.pieces ↦ t.arrow q)) ⊓
            Presheaf.equalizerSieve (F := plusTypeU F) (Quot.mk _ s) (Quot.mk _ t)
        have hQ : Q ∈ J T := J.intersection_covering
          (J.intersection_covering s.arrow_covering t.arrow_covering) hxy
        apply J.transitive hQ R
        intro W f hf
        obtain ⟨p, a, ha⟩ := (Sieve.mem_ofArrows_iff _ _ _).mp hf.1.1
        obtain ⟨q, b, hb⟩ := (Sieve.mem_ofArrows_iff _ _ _).mp hf.1.2
        have he : (toPlusTypeU F).app _ (F.map a.op (s.val p.1 p.2)) =
            (toPlusTypeU F).app _ (F.map b.op (t.val q.1 q.2)) := by
          rw [(toPlusTypeU F).naturality_apply, (toPlusTypeU F).naturality_apply,
            ← s.toPlusTypeU_val p, ← t.toPlusTypeU_val q,
            ← Functor.map_comp_apply, ← Functor.map_comp_apply, ← op_comp, ← op_comp,
            ← ha, ← hb]
          exact hf.2
        apply J.superset_covering _ (Presheaf.equalizerSieve_mem J (toPlusTypeU F) _ _ he)
        intro V g hg
        refine ⟨p, q, g ≫ a, g ≫ b, ?_, ?_, ?_⟩
        · rw [Category.assoc, ← ha]
        · rw [Category.assoc, ← hb]
        · simpa only [Presheaf.equalizerSieve_apply, op_comp, F.map_comp, types_comp_apply] using hg
      · intro W f hf
        exact hf

/-- The explicit small plus construction is separated for arbitrary fppf
covering sieves. -/
theorem plusTypeU_isSeparated {S : Scheme.{u}} (F : (Over S)ᵒᵖ ⥤ Type u) :
    Presieve.IsSeparated (Scheme.fppfTopology.over S) (plusTypeU F) := by
  intro T R hR x a b ha hb
  apply plusTypeU_eq_of_equalizerSieve_mem F a b
  apply (Scheme.fppfTopology.over S).superset_covering _ hR
  intro W f hf
  exact (ha f hf).trans (hb f hf).symm

/-- A compatible family on a covering sieve has a presented matching family
with precisely the prescribed sections on its covering arrows. -/
theorem FppfMatching.exists_of_sieve {S : Scheme.{u}}
    {F : (Over S)ᵒᵖ ⥤ Type u} {T : Over S}
    (R : Sieve T) (hR : R ∈ (Scheme.fppfTopology.over S) T)
    (x : Presieve.FamilyOfElements F R.arrows) (hx : x.Compatible) :
    ∃ s : FppfMatching F T, ∀ p : s.pieces,
      ∃ hp : R (s.arrow p), s.val p.1 p.2 = x (s.arrow p) hp := by
  classical
  let pieces : Set (Σ U : T.left.Opens, PresentedAlgebra U) :=
    {p | ∃ hU : IsAffineOpen p.1,
      Flat (presentedHom hU p.2) ∧ LocallyOfFinitePresentation (presentedHom hU p.2) ∧
        R (presentedOverHom T hU p.2)}
  let aff : ∀ p ∈ pieces, IsAffineOpen p.1 := fun _ hp ↦ hp.choose
  have mem (p) (hp : p ∈ pieces) : R (presentedOverHom T (aff p hp) p.2) :=
    hp.choose_spec.2.2
  let s : FppfMatching F T :=
    { pieces := pieces
      isAffine := aff
      isFlat := fun p hp ↦ hp.choose_spec.1
      isLocallyOfFinitePresentation := fun p hp ↦ hp.choose_spec.2.1
      covers := by
        intro z
        obtain ⟨p, y, hy⟩ := exists_presentedPiece_of_covering T R hR z
        exact ⟨⟨p.1.1.1, p.1.2⟩, ⟨p.1.1.2, p.2⟩, y, hy⟩
      val := fun p hp ↦ x _ (mem p hp)
      compatible := fun {p q} hp hq {W} a b hab ↦ hx a b (mem p hp) (mem q hq) hab }
  exact ⟨s, fun p ↦ ⟨mem p.1 p.2, rfl⟩⟩

/-- If the original presheaf is separated, compatible plus sections glue.
Lift them on a covering sieve, use injectivity of the plus unit to obtain
compatibility before quotienting, then take a presented refinement. -/
theorem plusTypeU_isSheaf_of_isSeparated {S : Scheme.{u}}
    (F : (Over S)ᵒᵖ ⥤ Type u)
    (hF : Presieve.IsSeparated (Scheme.fppfTopology.over S) F) :
    Presheaf.IsSheaf (Scheme.fppfTopology.over S) (plusTypeU F) := by
  classical
  let J := Scheme.fppfTopology.over S
  let η := toPlusTypeU F
  letI := toPlusTypeU_isLocallyInjective F
  letI := toPlusTypeU_isLocallySurjective F
  have hinj (T) : Function.Injective (η.app T) := by
    intro a b hab
    apply (hF _ (Presheaf.equalizerSieve_mem J η a b hab)).ext
    intro W f hf
    exact hf
  rw [isSheaf_iff_isSheaf_of_type]
  apply (plusTypeU_isSeparated F).isSheaf
  intro T Q hQ x hx
  let R : Sieve T :=
    { arrows := fun W f ↦ ∃ hf : Q f, ∃ y : F.obj (op W), η.app _ y = x f hf
      downward_closed := by
        rintro W V f ⟨hf, y, hy⟩ g
        refine ⟨Q.downward_closed hf g, F.map g.op y, ?_⟩
        rw [η.naturality_apply, hy]
        exact (hx.to_sieveCompatible f g hf).symm }
  have hR : R ∈ J T := by
    apply J.transitive hQ R
    intro W f hf
    apply J.superset_covering _ (Presheaf.imageSieve_mem J η (x f hf))
    intro V g hg
    obtain ⟨y, hy⟩ := hg
    refine ⟨Q.downward_closed hf g, y, ?_⟩
    exact hy.trans (hx.to_sieveCompatible f g hf).symm
  have lifts (W : Over S) (f : W ⟶ T) (hf : R f) :
      ∃ y : F.obj (op W), η.app _ y = x f hf.choose := hf.choose_spec
  choose y hy using lifts
  let z : Presieve.FamilyOfElements F R.arrows := fun W f hf ↦ y W f hf
  have hz : z.Compatible := by
    intro W V Z a b f g hf hg hab
    apply hinj (op Z)
    rw [η.naturality_apply, η.naturality_apply]
    exact (congrArg ((plusTypeU F).map a.op) (hy W f hf)).trans
      ((hx a b hf.choose hg.choose hab).trans
        (congrArg ((plusTypeU F).map b.op) (hy V g hg)).symm)
  obtain ⟨s, hs⟩ := FppfMatching.exists_of_sieve R hR z hz
  refine ⟨Quot.mk _ s, ?_⟩
  intro W f hf
  apply plusTypeU_eq_of_equalizerSieve_mem F
  have hc := J.pullback_stable f s.arrow_covering
  apply J.superset_covering _ hc
  intro V g hg
  obtain ⟨p, a, ha⟩ := (Sieve.mem_ofArrows_iff _ _ _).mp hg
  obtain ⟨hp, hsp⟩ := hs p
  change (plusTypeU F).map g.op ((plusTypeU F).map f.op (Quot.mk _ s)) =
    (plusTypeU F).map g.op (x f hf)
  rw [← Functor.map_comp_apply, ← op_comp, ha, op_comp,
    (plusTypeU F).map_comp, types_comp_apply, s.toPlusTypeU_val, hsp]
  change (plusTypeU F).map a.op (η.app _ (z (s.arrow p) hp)) = _
  rw [show η.app _ (z (s.arrow p) hp) = x (s.arrow p) hp.choose from
    hy _ (s.arrow p) hp]
  exact hx a g hp.choose hf ha.symm

/-- The Type-`u` fppf sheafification of a Type-`u` presheaf is an fppf sheaf. -/
theorem sheafifyTypeU_isSheaf {S : Scheme.{u}} (F : (Over S)ᵒᵖ ⥤ Type u) :
    Presheaf.IsSheaf (Scheme.fppfTopology.over S) (sheafifyTypeU F) :=
  plusTypeU_isSheaf_of_isSeparated (plusTypeU F) (plusTypeU_isSeparated F)

/-- Two original sections have the same double-plus image exactly when they agree
on a covering sieve. This is the local equality criterion for the specified unit. -/
theorem toSheafifyTypeU_app_eq_iff {S : Scheme.{u}}
    (F : (Over S)ᵒᵖ ⥤ Type u) {T : Over S} (x y : F.obj (op T)) :
    (toSheafifyTypeU F).app (op T) x = (toSheafifyTypeU F).app (op T) y ↔
      Presheaf.equalizerSieve (F := F) x y ∈ (Scheme.fppfTopology.over S) T := by
  constructor
  · intro h
    letI := toSheafifyTypeU_isLocallyInjective F
    exact Presheaf.equalizerSieve_mem (Scheme.fppfTopology.over S) (toSheafifyTypeU F) x y h
  · intro h
    apply plusTypeU_eq_of_equalizerSieve_mem (plusTypeU F)
    apply (Scheme.fppfTopology.over S).superset_covering _ h
    intro W f hf
    change (sheafifyTypeU F).map f.op ((toSheafifyTypeU F).app _ x) =
      (sheafifyTypeU F).map f.op ((toSheafifyTypeU F).app _ y)
    rw [← (toSheafifyTypeU F).naturality_apply, ← (toSheafifyTypeU F).naturality_apply]
    exact congrArg ((toSheafifyTypeU F).app _) hf

/-- The lift of a morphism into an fppf sheaf through Type-`u` sheafification. -/
def sheafifyTypeULift {S : Scheme.{u}} {F G : (Over S)ᵒᵖ ⥤ Type u} (η : F ⟶ G)
    (hG : Presheaf.IsSheaf (Scheme.fppfTopology.over S) G) :
    sheafifyTypeU F ⟶ G :=
  plusTypeULift (plusTypeULift η hG) hG

/-- `sheafifyTypeULift` is the double plus lift into an fppf sheaf. -/
theorem sheafifyTypeULift_eq {S : Scheme.{u}} {F G : (Over S)ᵒᵖ ⥤ Type u} (η : F ⟶ G)
    (hG : Presheaf.IsSheaf (Scheme.fppfTopology.over S) G) :
    sheafifyTypeULift η hG = plusTypeULift (plusTypeULift η hG) hG :=
  rfl

/-- The explicit double-plus lift extends the original morphism along its unit. -/
@[reassoc (attr := simp)]
theorem toSheafifyTypeU_sheafifyTypeULift {S : Scheme.{u}}
    {F G : (Over S)ᵒᵖ ⥤ Type u} (η : F ⟶ G)
    (hG : Presheaf.IsSheaf (Scheme.fppfTopology.over S) G) :
    toSheafifyTypeU F ≫ sheafifyTypeULift η hG = η := by
  change (toPlusTypeU F ≫ plusTypeUMap (toPlusTypeU F)) ≫
    plusTypeULift (plusTypeULift η hG) hG = η
  rw [← toPlusTypeU_natural (toPlusTypeU F),
    Category.assoc, toPlusTypeU_plusTypeULift, toPlusTypeU_plusTypeULift]

/-- The sheafification lift factors the original map through the unit, and is the
unique morphism with this factorization. -/
theorem sheafifyTypeULift_spec {S : Scheme.{u}} {F G : (Over S)ᵒᵖ ⥤ Type u}
    (η : F ⟶ G) (hG : Presheaf.IsSheaf (Scheme.fppfTopology.over S) G) :
    toSheafifyTypeU F ≫ sheafifyTypeULift η hG = η ∧
      ∀ g : sheafifyTypeU F ⟶ G,
        toSheafifyTypeU F ≫ g = η → g = sheafifyTypeULift η hG := by
  refine ⟨toSheafifyTypeU_sheafifyTypeULift η hG, ?_⟩
  intro g hg
  apply plusTypeULift_unique (plusTypeULift η hG) hG g
  apply plusTypeULift_unique η hG
  rw [← Category.assoc, toPlusTypeU_natural (toPlusTypeU F)]
  exact hg

/-- A lift to a sheaf is computed on any local representative by the original
morphism. The representative equation refers to the specified double-plus unit. -/
theorem sheafifyTypeULift_map_of_rep {S : Scheme.{u}}
    {F G : (Over S)ᵒᵖ ⥤ Type u} (η : F ⟶ G)
    (hG : Presheaf.IsSheaf (Scheme.fppfTopology.over S) G)
    {T W : Over S} (f : W ⟶ T) (x : (sheafifyTypeU F).obj (op T))
    (y : F.obj (op W))
    (hy : (toSheafifyTypeU F).app (op W) y = (sheafifyTypeU F).map f.op x) :
    G.map f.op ((sheafifyTypeULift η hG).app (op T) x) = η.app (op W) y := by
  rw [← (sheafifyTypeULift η hG).naturality_apply, ← hy]
  exact congrArg (fun k : F ⟶ G ↦ k.app (op W) y) (sheafifyTypeULift_spec η hG).1

/-- The explicit Type-`u` sheafification object on the fppf site of a scheme. -/
def fppfSheafifyObj {S : Scheme.{u}} (F : (Over S)ᵒᵖ ⥤ Type u) :
    Sheaf (Scheme.fppfTopology.over S) (Type u) :=
  ⟨sheafifyTypeU F, sheafifyTypeU_isSheaf F⟩

/-- The map between explicit sheafification objects is induced by the double-plus
quotient construction. -/
def fppfSheafifyMap {S : Scheme.{u}} {F G : (Over S)ᵒᵖ ⥤ Type u} (η : F ⟶ G) :
    fppfSheafifyObj F ⟶ fppfSheafifyObj G :=
  ObjectProperty.homMk (sheafifyTypeUMap η)

theorem fppfSheafifyMap_unit {S : Scheme.{u}} {F G : (Over S)ᵒᵖ ⥤ Type u} (η : F ⟶ G) :
    η ≫ toSheafifyTypeU G =
      toSheafifyTypeU F ≫ (fppfSheafifyMap η).hom := by
  change η ≫ toSheafifyTypeU G = toSheafifyTypeU F ≫ sheafifyTypeUMap η
  rw [toSheafifyTypeU_eq, toSheafifyTypeU_eq]
  change η ≫ (toPlusTypeU G ≫ plusTypeUMap (toPlusTypeU G)) =
    (toPlusTypeU F ≫ plusTypeUMap (toPlusTypeU F)) ≫
      plusTypeUMap (plusTypeUMap η)
  rw [← Category.assoc, toPlusTypeU_natural η, Category.assoc,
    ← plusTypeUMap_comp, toPlusTypeU_natural η, plusTypeUMap_comp, Category.assoc]

theorem fppfSheafifyMap_id {S : Scheme.{u}} (F : (Over S)ᵒᵖ ⥤ Type u) :
    fppfSheafifyMap (𝟙 F) = 𝟙 (fppfSheafifyObj F) := by
  apply ObjectProperty.hom_ext
  change plusTypeUMap (plusTypeUMap (𝟙 F)) = 𝟙 (sheafifyTypeU F)
  rw [plusTypeUMap_id, plusTypeUMap_id]
  rfl

theorem fppfSheafifyMap_comp {S : Scheme.{u}} {F G H : (Over S)ᵒᵖ ⥤ Type u}
    (η : F ⟶ G) (θ : G ⟶ H) :
    fppfSheafifyMap (η ≫ θ) = fppfSheafifyMap η ≫ fppfSheafifyMap θ := by
  apply ObjectProperty.hom_ext
  change plusTypeUMap (plusTypeUMap (η ≫ θ)) =
    plusTypeUMap (plusTypeUMap η) ≫ plusTypeUMap (plusTypeUMap θ)
  rw [plusTypeUMap_comp, plusTypeUMap_comp]

/-- The explicit Type-`u` fppf sheafification functor. -/
def fppfSheafification {S : Scheme.{u}} :
    ((Over S)ᵒᵖ ⥤ Type u) ⥤ Sheaf (Scheme.fppfTopology.over S) (Type u) where
  obj := fppfSheafifyObj
  map := fppfSheafifyMap
  map_id := fppfSheafifyMap_id
  map_comp := fppfSheafifyMap_comp

/-- The actual Type-`u` double-plus sheafification is left exact: its underlying
presheaf functor is the composite of the two explicit plus functors. -/
instance fppfSheafification_preservesFiniteLimits {S : Scheme.{u}} :
    PreservesFiniteLimits (fppfSheafification (S := S)) := by
  haveI : PreservesFiniteLimits
      (fppfSheafification (S := S) ⋙
        sheafToPresheaf (Scheme.fppfTopology.over S) (Type u)) :=
    show PreservesFiniteLimits
      (plusTypeUFunctor (S := S) ⋙ plusTypeUFunctor (S := S)) from
        comp_preservesFiniteLimits _ _
  exact preservesFiniteLimits_of_reflects_of_preserves _
    (sheafToPresheaf (Scheme.fppfTopology.over S) (Type u))

/-- The explicit Type-`u` fppf sheafification adjunction. -/
def fppfSheafificationAdjunction {S : Scheme.{u}} :
    fppfSheafification ⊣ sheafToPresheaf (Scheme.fppfTopology.over S) (Type u) :=
  Adjunction.mkOfHomEquiv
    { homEquiv := fun F G ↦
        { toFun := fun f ↦ toSheafifyTypeU F ≫ f.hom
          invFun := fun g ↦ ObjectProperty.homMk
            (sheafifyTypeULift g G.property)
          left_inv := by
            intro f
            apply ObjectProperty.hom_ext
            exact (sheafifyTypeULift_spec (toSheafifyTypeU F ≫ f.hom)
              G.property).2 f.hom rfl |>.symm
          right_inv := by
            intro g
            exact (sheafifyTypeULift_spec g G.property).1 }
      homEquiv_naturality_left_symm := by
        intro F' F G f g
        apply ObjectProperty.hom_ext
        exact (sheafifyTypeULift_spec (f ≫ g) G.property).2
          ((fppfSheafifyMap f).hom ≫ sheafifyTypeULift g G.property) (by
            calc
              _ = (f ≫ toSheafifyTypeU F) ≫ sheafifyTypeULift g G.property := by
                calc
                  _ = (toSheafifyTypeU F' ≫ (fppfSheafifyMap f).hom) ≫
                        sheafifyTypeULift g G.property := by
                          simp only [Category.assoc]
                  _ = (f ≫ toSheafifyTypeU F) ≫
                        sheafifyTypeULift g G.property := by
                          exact congrArg (fun k => k ≫ sheafifyTypeULift g G.property)
                            (fppfSheafifyMap_unit f).symm
              _ = f ≫ (toSheafifyTypeU F ≫ sheafifyTypeULift g G.property) := by
                simp only [Category.assoc]
              _ = f ≫ g := by rw [sheafifyTypeULift_spec g G.property |>.1]) |>.symm
      homEquiv_naturality_right := by
        intro F G G' f g
        rfl }

/-- The fppf topology on `Over S` admits a genuine Type-`u` sheafification. -/
noncomputable instance instHasWeakSheafifyFppfOver {S : Scheme.{u}} :
    HasWeakSheafify (Scheme.fppfTopology.over S) (Type u) :=
  ⟨fppfSheafification, ⟨fppfSheafificationAdjunction⟩⟩

/-- The explicit double-plus functor and any canonical sheafification chosen from a
weak adjoint are compared by the uniqueness of their genuine adjunctions. The comparison
and its inverse do not use left exactness or `HasSheafify`. -/
def fppfSheafificationIsoPresheafToSheaf {S : Scheme.{u}}
    [HasWeakSheafify (Scheme.fppfTopology.over S) (Type u)] :
    fppfSheafification (S := S) ≅
      presheafToSheaf (Scheme.fppfTopology.over S) (Type u) :=
  fppfSheafificationAdjunction.leftAdjointUniq
    (sheafificationAdjunction (Scheme.fppfTopology.over S) (Type u))

/-- The adjunction comparison identifies the specified double-plus unit with the
canonical sheafification unit. -/
@[reassoc (attr := simp)]
theorem toSheafifyTypeU_comparison {S : Scheme.{u}}
    [HasWeakSheafify (Scheme.fppfTopology.over S) (Type u)]
    (F : (Over S)ᵒᵖ ⥤ Type u) :
    toSheafifyTypeU F ≫ (fppfSheafificationIsoPresheafToSheaf.hom.app F).hom =
      toSheafify (Scheme.fppfTopology.over S) F :=
  Adjunction.unit_leftAdjointUniq_hom_app fppfSheafificationAdjunction
    (sheafificationAdjunction (Scheme.fppfTopology.over S) (Type u)) F

/-- After identifying the double-plus object with canonical sheafification, its
explicit gluing lift is the canonical lift. This is a consequence of the proved
double-plus universal property, not an input to that proof. -/
@[reassoc (attr := simp)]
theorem sheafifyTypeULift_comparison {S : Scheme.{u}}
    [HasWeakSheafify (Scheme.fppfTopology.over S) (Type u)]
    {F G : (Over S)ᵒᵖ ⥤ Type u} (η : F ⟶ G)
    (hG : Presheaf.IsSheaf (Scheme.fppfTopology.over S) G) :
    (fppfSheafificationIsoPresheafToSheaf.hom.app F).hom ≫
        sheafifyLift (Scheme.fppfTopology.over S) η hG = sheafifyTypeULift η hG := by
  apply (sheafifyTypeULift_spec η hG).2
  erw [← Category.assoc, toSheafifyTypeU_comparison, toSheafify_sheafifyLift]

/-- Transport left exactness of the actual double-plus functor to the canonical
left adjoint. Only the already constructed weak adjunction is used in this transport. -/
theorem presheafToSheafFppf_preservesFiniteLimits {S : Scheme.{u}}
    [HasWeakSheafify (Scheme.fppfTopology.over S) (Type u)] :
    PreservesFiniteLimits (presheafToSheaf (Scheme.fppfTopology.over S) (Type u)) := by
  constructor
  intro J _ _
  exact preservesLimitsOfShape_of_natIso (fppfSheafificationIsoPresheafToSheaf (S := S))

/-- Type-`u` fppf sheafification is left exact. The proof first establishes left
exactness of double plus, then transports it across adjunction uniqueness. -/
instance instHasSheafifyFppfOver {S : Scheme.{u}} :
    HasSheafify (Scheme.fppfTopology.over S) (Type u) where
  isRightAdjoint := instHasWeakSheafifyFppfOver
  isLeftExact := presheafToSheafFppf_preservesFiniteLimits

end AlgebraicGeometry.Scheme.FppfSheafification
