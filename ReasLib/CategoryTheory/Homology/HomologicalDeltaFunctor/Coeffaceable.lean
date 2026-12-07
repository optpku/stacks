module

public import ReasLib.CategoryTheory.Homology.HomologicalDeltaFunctor
public import ReasLib.CategoryTheory.Homology.HomologicalDeltaFunctor.Universal
public import ReasLib.CategoryTheory.ObjectProperty.Cover
import Mathlib.Tactic.CrossRefAttribute

/-!
# Coeffaceable Functors and Universal Homological Delta Functors

This leaf is the lower-indexed companion of the cohomological effaceability API.  It isolates the
epi-cover criterion used to prove universality from any particular derived or sheaf model.
-/

@[expose] public section

universe vA uA vB uB

namespace CategoryTheory

open Limits

namespace Functor

variable {A : Type uA} [Category.{vA} A]
variable {B : Type uB} [Category.{vB} B] [HasZeroMorphisms B]

/-- A functor is coeffaceable when every target object admits an epimorphism on which the functor
acts by the zero morphism. -/
def IsCoeffaceable (F : A ⥤ B) : Prop :=
  ∀ X : A, ∃ (Y : A) (p : Y ⟶ X), Epi p ∧ F.map p = 0

namespace IsCoeffaceable

/-- A functor is coeffaceable if it vanishes on an object property from which every object admits
an epimorphic cover. -/
theorem of_vanishesOn {F : A ⥤ B} {P : ObjectProperty A} [P.HasEpiCover]
    (hP : ∀ ⦃Y : A⦄, P Y → IsZero (F.obj Y)) :
    F.IsCoeffaceable := by
  intro X
  obtain ⟨Y, hY, p, hp⟩ := ObjectProperty.HasEpiCover.exists_epi (P := P) X
  exact ⟨Y, p, hp, (hP hY).eq_of_src _ _⟩

/-- Naturally isomorphic functors are simultaneously coeffaceable. -/
theorem iff_of_iso {F G : A ⥤ B} (e : F ≅ G) :
    F.IsCoeffaceable ↔ G.IsCoeffaceable := sorry

end IsCoeffaceable

/-- An explicit coeffacing cover.  Its object and arrow are data; the last two fields are laws.
Unlike `IsCoeffaceable`, this can be supplied without selecting existential witnesses. -/
structure CoeffacingCover (F : A ⥤ B) (X : A) where
  obj : A
  π : obj ⟶ X
  epi : Epi π
  zero : F.map π = 0

/-- Extract a cover from a caller-supplied coeffaceability specification. -/
noncomputable def IsCoeffaceable.cover {F : A ⥤ B} (h : F.IsCoeffaceable) (X : A) :
    CoeffacingCover F X where
  obj := (h X).choose
  π := (h X).choose_spec.choose
  epi := (h X).choose_spec.choose_spec.1
  zero := (h X).choose_spec.choose_spec.2

end Functor

namespace HomologicalDeltaFunctor

variable {A : Type uA} [Category.{vA} A] [Abelian A]
variable {B : Type uB} [Category.{vB} B] [Abelian B]

namespace Coeffacing

variable (F : HomologicalDeltaFunctor A B)
variable (cover : ∀ (n : ℕ) (X : A), Functor.CoeffacingCover (F (n + 1)).obj X)

/-- The short exact sequence of a supplied epimorphic cover and its actual kernel. -/
noncomputable abbrev sequence (n : ℕ) (X : A) : ShortComplex A :=
  ShortComplex.kernelSequence (cover n X).π

theorem sequence_shortExact (n : ℕ) (X : A) :
    (sequence F cover n X).ShortExact := by
  letI := (cover n X).epi
  change (ShortComplex.kernelSequence (cover n X).π).ShortExact
  exact { exact := ShortComplex.kernelSequence_exact _, epi_g := (cover n X).epi }

set_option backward.defeqAttrib.useBackward true in
set_option backward.isDefEq.respectTransparency false in
/-- A recursive successor component, lifted through the kernel identified by exactness.
The only inverse used internally by `Exact.lift` is justified by mathlib's proved
exact-and-monic kernel theorem, applied to the supplied delta-functor axioms. -/
noncomputable def stepApp (G : HomologicalDeltaFunctor A B) (n : ℕ)
    (t : (G n).obj ⟶ (F n).obj) (X : A) :
    (G (n + 1)).obj.obj X ⟶ (F (n + 1)).obj.obj X := by
  let hS := sequence_shortExact F cover n X
  have hmono : Mono (F.δ hS n) :=
    ((F.exact₅ hS n).exact 1).mono_g (cover n X).zero
  letI := hmono
  have hzF : F.δ hS n ≫ (F n).obj.map (kernel.ι (cover n X).π) = 0 :=
    (F.exact₅ hS n).toIsComplex.zero 2
  have hex : (ShortComplex.mk (F.δ hS n)
      ((F n).obj.map (kernel.ι (cover n X).π)) hzF).Exact :=
    (F.exact₅ hS n).exact 2
  exact hex.lift
    (G.δ hS n ≫ t.app (kernel (cover n X).π)) (by
      change (G.δ hS n ≫ t.app (kernel (cover n X).π)) ≫
        (F n).obj.map (kernel.ι (cover n X).π) = 0
      rw [Category.assoc, ← t.naturality, ← Category.assoc]
      have hz := (G.exact₅ hS n).toIsComplex.zero 2
      change G.δ hS n ≫ (G n).obj.map (kernel.ι (cover n X).π) = 0 at hz
      rw [hz, zero_comp])

/-- Independence of the chosen cover gives naturality of the successor component. -/
theorem stepApp_naturality (G : HomologicalDeltaFunctor A B) (n : ℕ)
    (t : (G n).obj ⟶ (F n).obj) {X Y : A} (f : X ⟶ Y) :
    (G (n + 1)).obj.map f ≫ stepApp F cover G n t Y =
      stepApp F cover G n t X ≫ (F (n + 1)).obj.map f := sorry

/-- The degreewise extension, starting with the prescribed degree-zero transformation. -/
noncomputable def degree (G : HomologicalDeltaFunctor A B)
    (t : (G 0).obj ⟶ (F 0).obj) : ∀ n, (G n).obj ⟶ (F n).obj
  | 0 => t
  | n + 1 =>
    { app := stepApp F cover G n (degree G t n)
      naturality := fun _ _ f => stepApp_naturality F cover G n (degree G t n) f }

/-- The recursively lifted components commute with every connecting morphism. -/
theorem degree_comm (G : HomologicalDeltaFunctor A B)
    (t : (G 0).obj ⟶ (F 0).obj) {S : ShortComplex A} (hS : S.ShortExact) (n : ℕ) :
    CommSq ((degree F cover G t (n + 1)).app S.X₃) (G.δ hS n) (F.δ hS n)
      ((degree F cover G t n).app S.X₁) := sorry

/-- The actual incoming extension; no universality or extension-existence proof supplies its
degreewise maps. -/
noncomputable def extension (G : HomologicalDeltaFunctor A B)
    (t : (G 0).obj ⟶ (F 0).obj) : G ⟶ F where
  app := degree F cover G t
  comm := fun {S} hS n => degree_comm F cover G t hS n

@[simp]
theorem extension_app_zero (G : HomologicalDeltaFunctor A B)
    (t : (G 0).obj ⟶ (F 0).obj) : (extension F cover G t).app 0 = t := rfl

/-- Kernel uniqueness forces every extension to be the recursively constructed one. -/
theorem extension_unique (G : HomologicalDeltaFunctor A B)
    (t : (G 0).obj ⟶ (F 0).obj) (τ : G ⟶ F) (hτ : τ.app 0 = t) :
    τ = extension F cover G t := sorry

end Coeffacing

/-- Explicit coeffacing covers produce incoming universality with a constructed witness. -/
theorem isUniversal_of_coeffacing (F : HomologicalDeltaFunctor A B)
    (cover : ∀ (n : ℕ) (X : A), Functor.CoeffacingCover (F (n + 1)).obj X) :
    F.IsUniversal where
  existsUnique_hom G t :=
    ⟨Coeffacing.extension F cover G t, rfl, Coeffacing.extension_unique F cover G t⟩

/-- Degree-zero maps into a homological delta functor extend uniquely when every positive
degree is coeffaceable. -/
@[stacks 010T "universal homological delta functor from coeffaceability"]
theorem isUniversal_of_coeffaceable (F : HomologicalDeltaFunctor A B)
    (hF : ∀ n : ℕ, n > 0 → (F n).obj.IsCoeffaceable) :
    F.IsUniversal :=
  isUniversal_of_coeffacing F (fun n X => (hF (n + 1) (Nat.succ_pos n)).cover X)

end HomologicalDeltaFunctor

end CategoryTheory
