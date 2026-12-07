module

public import Mathlib.Algebra.Homology.ExactSequence
public import Mathlib.Algebra.Homology.ShortComplex.ShortExact
public import Mathlib.Combinatorics.Quiver.ReflQuiver
public import Mathlib.Tactic.CrossRefAttribute

/-!
# Cohomological Delta Functors

This module owns the general category-theoretic interface for cohomological
delta functors.  It is formulated for preadditive categories and short exact
sequences, independently of the derived-category or sheaf-theoretic settings
that supply such functors.
-/

@[expose] public section

namespace CategoryTheory

open ComposableArrows

universe vA uA vB uB

/-- A cohomological delta functor from `A` to `B` consists of additive degreewise
functors, connecting morphisms on short exact
sequences, and the associated long-exactness and naturality data. -/
@[stacks 010Q]
structure CohomologicalDeltaFunctor (A : Type uA) [Category.{vA} A] [Preadditive A]
    (B : Type uB) [Category.{vB} B] [Preadditive B] where
  /-- The additive functor in each nonnegative degree. -/
  F : ℕ → A ⥤+ B
  /-- The connecting morphism associated to a short exact sequence in degree `n`. -/
  δ ⦃S : ShortComplex A⦄ (hS : S.ShortExact) (n : ℕ) :
    (F n).obj.obj S.X₃ ⟶ (F (n + 1)).obj.obj S.X₁
  /-- The degree-zero image of the first map of a short exact sequence is monic. -/
  mono_map_f_zero ⦃S : ShortComplex A⦄ (hS : S.ShortExact) : Mono ((F 0).obj.map S.f)
  /-- The standard five-arrow window in the induced long exact sequence is exact. -/
  exact₅ ⦃S : ShortComplex A⦄ (hS : S.ShortExact) (n : ℕ) :
    (mk₅ ((F n).obj.map S.f) ((F n).obj.map S.g) (δ hS n)
      ((F (n + 1)).obj.map S.f) ((F (n + 1)).obj.map S.g)).Exact
  /-- The connecting morphisms are natural in morphisms of short exact sequences. -/
  δ_naturality ⦃S T : ShortComplex A⦄ (hS : S.ShortExact) (hT : T.ShortExact)
      (φ : S ⟶ T) (n : ℕ) :
    CommSq ((F n).obj.map φ.τ₃) (δ hS n) (δ hT n) ((F (n + 1)).obj.map φ.τ₁)

namespace CohomologicalDeltaFunctor

variable {A : Type uA} [Category.{vA} A] [Preadditive A]
variable {B : Type uB} [Category.{vB} B] [Preadditive B]

/-- Exactness at the middle object after applying the degree-`n` functor. -/
theorem map_exact (F : CohomologicalDeltaFunctor A B) {S : ShortComplex A}
    (hS : S.ShortExact) (n : ℕ) :
    (S.map (F.F n).obj).Exact := by
  exact (F.exact₅ hS n).exact 0

/-- The image of the second map is annihilated by the connecting morphism. -/
@[simp, reassoc]
theorem map_g_comp_δ (F : CohomologicalDeltaFunctor A B) {S : ShortComplex A}
    (hS : S.ShortExact) (n : ℕ) :
    (F.F n).obj.map S.g ≫ F.δ hS n = 0 := by
  exact (F.exact₅ hS n).toIsComplex.zero 1

/-- Exactness at the third degree-`n` term and the connecting morphism. -/
theorem exact_map_g_δ (F : CohomologicalDeltaFunctor A B) {S : ShortComplex A}
    (hS : S.ShortExact) (n : ℕ) :
    (ShortComplex.mk ((F.F n).obj.map S.g) (F.δ hS n) (F.map_g_comp_δ hS n)).Exact := by
  exact (F.exact₅ hS n).exact 1

/-- The connecting morphism is annihilated by the next first map. -/
@[simp, reassoc]
theorem δ_comp_map_f (F : CohomologicalDeltaFunctor A B) {S : ShortComplex A}
    (hS : S.ShortExact) (n : ℕ) :
    F.δ hS n ≫ (F.F (n + 1)).obj.map S.f = 0 := by
  exact (F.exact₅ hS n).toIsComplex.zero 2

/-- Exactness at the next first term after the connecting morphism. -/
theorem exact_δ_map_f (F : CohomologicalDeltaFunctor A B) {S : ShortComplex A}
    (hS : S.ShortExact) (n : ℕ) :
    (ShortComplex.mk (F.δ hS n) ((F.F (n + 1)).obj.map S.f)
      (F.δ_comp_map_f hS n)).Exact := by
  exact (F.exact₅ hS n).exact 2

/-- The connecting morphism of a split short exact sequence vanishes. -/
theorem δ_eq_zero_of_section (F : CohomologicalDeltaFunctor A B) {S : ShortComplex A}
    (hS : S.ShortExact) (s : S.X₃ ⟶ S.X₂) (hs : s ≫ S.g = 𝟙 S.X₃) (n : ℕ) :
    F.δ hS n = 0 := by
  calc
    F.δ hS n = (F.F n).obj.map (s ≫ S.g) ≫ F.δ hS n := by rw [hs]; simp
    _ = (F.F n).obj.map s ≫ ((F.F n).obj.map S.g ≫ F.δ hS n) := by
      rw [Functor.map_comp, Category.assoc]
    _ = 0 := by rw [F.map_g_comp_δ hS n, Limits.comp_zero]

/-- Assemble the five-arrow long-exactness window from its adjacent exactness pieces. -/
theorem exact₅_of_adjacent_exactness
    {F : ℕ → A ⥤+ B}
    {δ : ∀ ⦃S : ShortComplex A⦄ (_hS : S.ShortExact) (n : ℕ),
      (F n).obj.obj S.X₃ ⟶ (F (n + 1)).obj.obj S.X₁}
    (map_g_comp_δ : ∀ ⦃S : ShortComplex A⦄ (hS : S.ShortExact) (n : ℕ),
      (F n).obj.map S.g ≫ δ hS n = 0)
    (δ_comp_map_f : ∀ ⦃S : ShortComplex A⦄ (hS : S.ShortExact) (n : ℕ),
      δ hS n ≫ (F (n + 1)).obj.map S.f = 0)
    (map_exact : ∀ ⦃S : ShortComplex A⦄ (_hS : S.ShortExact) (n : ℕ), (S.map (F n).obj).Exact)
    (exact_map_g_δ : ∀ ⦃S : ShortComplex A⦄ (hS : S.ShortExact) (n : ℕ),
      (ShortComplex.mk ((F n).obj.map S.g) (δ hS n) (map_g_comp_δ hS n)).Exact)
    (exact_δ_map_f : ∀ ⦃S : ShortComplex A⦄ (hS : S.ShortExact) (n : ℕ),
      (ShortComplex.mk (δ hS n) ((F (n + 1)).obj.map S.f) (δ_comp_map_f hS n)).Exact)
    {S : ShortComplex A} (hS : S.ShortExact) (n : ℕ) :
    (mk₅ ((F n).obj.map S.f) ((F n).obj.map S.g) (δ hS n)
      ((F (n + 1)).obj.map S.f) ((F (n + 1)).obj.map S.g)).Exact := by
  apply exact_of_δ₀
  · exact (map_exact hS n).exact_toComposableArrows
  apply exact_of_δ₀
  · exact (exact_map_g_δ hS n).exact_toComposableArrows
  apply exact_of_δ₀
  · exact (exact_δ_map_f hS n).exact_toComposableArrows
  apply exact_of_δ₀
  · exact (map_exact hS (n + 1)).exact_toComposableArrows
  exact exact₁ _

/-- A morphism of cohomological delta functors is a family of degreewise natural
transformations compatible with all connecting morphisms. -/
@[ext, stacks 010R]
structure Hom (F G : CohomologicalDeltaFunctor A B) where
  /-- The degreewise natural transformations. -/
  app (n : ℕ) : (F.F n).obj ⟶ (G.F n).obj
  /-- Compatibility of the degreewise transformations with connecting morphisms. -/
  comm ⦃S : ShortComplex A⦄ (hS : S.ShortExact) (n : ℕ) :
    CommSq ((app n).app S.X₃) (F.δ hS n) (G.δ hS n) ((app (n + 1)).app S.X₁)

namespace Hom

/-- The identity morphism of a cohomological delta functor. -/
def id (F : CohomologicalDeltaFunctor A B) : Hom F F where
  app n := 𝟙 ((F.F n).obj)
  comm := by
    intro S hS n
    exact ⟨by simp⟩

/-- Composition of morphisms of cohomological delta functors. -/
def comp {F G H : CohomologicalDeltaFunctor A B} (τ : Hom F G) (σ : Hom G H) : Hom F H where
  app n := τ.app n ≫ σ.app n
  comm := by
    intro S hS n
    exact (τ.comm hS n).horiz_comp (σ.comm hS n)


/-- Left composition with the identity morphism does not change a morphism of
cohomological delta functors. -/
@[simp]
theorem id_comp {F G : CohomologicalDeltaFunctor A B} (τ : Hom F G) :
    comp (id F) τ = τ := by
  apply Hom.ext
  funext n
  exact Category.id_comp (τ.app n)

/-- Right composition with the identity morphism does not change a morphism of
cohomological delta functors. -/
@[simp]
theorem comp_id {F G : CohomologicalDeltaFunctor A B} (τ : Hom F G) :
    comp τ (id G) = τ := by
  apply Hom.ext
  funext n
  exact Category.comp_id (τ.app n)

/-- Composition of morphisms of cohomological delta functors is associative. -/
theorem assoc {F G H I : CohomologicalDeltaFunctor A B}
    (τ : Hom F G) (σ : Hom G H) (υ : Hom H I) :
    comp (comp τ σ) υ = comp τ (comp σ υ) := by
  apply Hom.ext
  funext n
  exact Category.assoc (τ.app n) (σ.app n) (υ.app n)

end Hom

/-- The canonical category uses the given degreewise morphisms and their actual composition. -/
instance category : Category (CohomologicalDeltaFunctor A B) where
  Hom := Hom
  id := Hom.id
  comp := Hom.comp
  id_comp := Hom.id_comp
  comp_id := Hom.comp_id
  assoc := Hom.assoc

/-- The degreewise component of the identity morphism. -/
@[simp]
theorem id_app (F : CohomologicalDeltaFunctor A B) (n : ℕ) :
    (𝟙 F : F ⟶ F).app n = 𝟙 ((F.F n).obj) := rfl

/-- The degreewise component of a composite of morphisms. -/
@[simp]
theorem comp_app {F G H : CohomologicalDeltaFunctor A B} (τ : F ⟶ G) (σ : G ⟶ H)
    (n : ℕ) :
    (τ ≫ σ).app n = τ.app n ≫ σ.app n := rfl

/-- Compatibility name for the standard isomorphism of cohomological delta functors. -/
abbrev HomIso (F G : CohomologicalDeltaFunctor A B) := F ≅ G

namespace HomIso

/-- Compatibility name for the standard identity isomorphism. -/
abbrev refl (F : CohomologicalDeltaFunctor A B) : HomIso F F :=
  CategoryTheory.Iso.refl F

/-- Compatibility name for the standard inverse isomorphism. -/
abbrev symm {F G : CohomologicalDeltaFunctor A B} (e : HomIso F G) : HomIso G F :=
  CategoryTheory.Iso.symm e

/-- Compatibility name for standard composition of isomorphisms. -/
abbrev trans {F G H : CohomologicalDeltaFunctor A B}
    (e : HomIso F G) (e' : HomIso G H) : HomIso F H :=
  e ≪≫ e'

end HomIso

/-- A cohomological delta functor is universal when every degree-zero natural
transformation out of it extends uniquely to a morphism of delta functors. -/
@[stacks 010S]
class IsUniversal (F : CohomologicalDeltaFunctor A B) : Prop where
  /-- The universal degree-zero extension property. -/
  existsUnique_hom (G : CohomologicalDeltaFunctor A B) (t : (F.F 0).obj ⟶ (G.F 0).obj) :
    ∃! τ : Hom F G, τ.app 0 = t

namespace IsUniversal

/-- A morphism out of a universal cohomological delta functor is determined by its
degree-zero component. -/
theorem hom_ext
    {F G : CohomologicalDeltaFunctor A B} [IsUniversal F]
    {τ σ : Hom F G} (h : τ.app 0 = σ.app 0) :
    τ = σ := by
  obtain ⟨u, _, hu⟩ := existsUnique_hom G (τ.app 0)
  exact (hu τ rfl).trans (hu σ h.symm).symm

/-- An isomorphism out of a universal cohomological delta functor is determined by its
degree-zero component. -/
theorem iso_ext
    {F G : CohomologicalDeltaFunctor A B} [IsUniversal F]
    {e e' : HomIso F G} (h : e.hom.app 0 = e'.hom.app 0) :
    e = e' := by
  have hh : e.hom = e'.hom := hom_ext h
  have hi : e.inv = e'.inv := by
    calc
      e.inv = e.inv ≫ 𝟙 F := (Category.comp_id e.inv).symm
      _ = e.inv ≫ (e'.hom ≫ e'.inv) := by rw [e'.hom_inv_id]
      _ = (e.inv ≫ e'.hom) ≫ e'.inv := by rw [Category.assoc]
      _ = (e.inv ≫ e.hom) ≫ e'.inv := by rw [hh]
      _ = e'.inv := by rw [e.inv_hom_id, Category.id_comp]
  exact Iso.ext hh

/-- Universal cohomological delta functors with a prescribed common degree-zero term are
uniquely isomorphic. -/
@[stacks 010U]
theorem uniqueIso
    {F : A ⥤ B}
    {G H : CohomologicalDeltaFunctor A B}
    [IsUniversal G] [IsUniversal H]
    (eG : (G.F 0).obj ≅ F) (eH : (H.F 0).obj ≅ F) :
    ∃! e : HomIso G H, e.hom.app 0 = eG.hom ≫ eH.inv := by
  obtain ⟨τ, hτ, _⟩ := existsUnique_hom H (eG.hom ≫ eH.inv)
  obtain ⟨σ, hσ, _⟩ := existsUnique_hom G (eH.hom ≫ eG.inv)
  let e : HomIso G H :=
    { hom := τ
      inv := σ
      hom_inv_id := hom_ext (by simp [comp_app, id_app, hτ, hσ, Category.assoc])
      inv_hom_id := hom_ext (by simp [comp_app, id_app, hτ, hσ, Category.assoc]) }
  refine ⟨e, hτ, ?_⟩
  intro e' he'
  exact iso_ext (he'.trans hτ.symm)

/-- Universal cohomological delta functors are uniquely isomorphic once their degree-zero
comparison is an isomorphism.  The `IsIso` proof is an ordinary argument so a client can use a
one-off certificate without introducing a local instance. -/
theorem uniqueIso_of_isIso
    {G H : CohomologicalDeltaFunctor A B}
    [IsUniversal G] [IsUniversal H]
    (t : (G.F 0).obj ⟶ (H.F 0).obj) (ht : IsIso t) :
    ∃! e : HomIso G H, e.hom.app 0 = t := by
  letI := ht
  simpa using (uniqueIso (asIso t) (Iso.refl ((H.F 0).obj)))

end IsUniversal

end CohomologicalDeltaFunctor

end CategoryTheory
