module

public import Mathlib.AlgebraicGeometry.Cover.Open

@[expose] public section

open CategoryTheory

universe u v w

namespace AlgebraicGeometry.Scheme

/-- A family of scheme morphisms is a Zariski precover exactly when every map is an open
immersion and the ranges of the maps cover the target scheme. -/
theorem ofArrows_mem_zariskiPrecoverage_iff
    {T : Scheme.{u}} {I : Type v} (X : I → Scheme.{u}) (f : ∀ i, X i ⟶ T) :
    Presieve.ofArrows X f ∈ zariskiPrecoverage T ↔
      (∀ i, IsOpenImmersion (f i)) ∧ (⋃ i, Set.range (f i)) = Set.univ := by
  rw [ofArrows_mem_precoverage_iff]
  constructor
  · rintro ⟨hcover, hopen⟩
    exact ⟨hopen, Set.eq_univ_iff_forall.mpr (fun x ↦ Set.mem_iUnion.mpr (hcover x))⟩
  · rintro ⟨hopen, hcover⟩
    exact ⟨fun x ↦ Set.mem_iUnion.mp (hcover ▸ Set.mem_univ x), hopen⟩

/-- An arbitrarily indexed Zariski cover has a small subfamily containing a representative
of every image open.  The return map records which representative has the same image as each
original member.  Representatives are selected only inside this proposition. -/
theorem exists_small_zariski_subcover {S : Scheme.{u}} {I : Type v}
    (X : I → Scheme.{u}) (f : ∀ i, X i ⟶ S)
    (h : Presieve.ofArrows X f ∈ zariskiPrecoverage S) :
    ∃ (J : Type u) (a : J → I) (r : I → J),
      (∀ i, Set.range (f i) = Set.range (f (a (r i)))) ∧
      Presieve.ofArrows (fun j ↦ X (a j)) (fun j ↦ f (a j)) ∈ zariskiPrecoverage S := by
  classical
  let J := Set.range (fun i ↦ Set.range (f i))
  have hex : ∀ j : J, ∃ i : I, Set.range (f i) = j.1 := fun j ↦ j.2
  choose a ha using hex
  let r : I → J := fun i ↦ ⟨Set.range (f i), i, rfl⟩
  have hr (i : I) : Set.range (f i) = Set.range (f (a (r i))) := (ha (r i)).symm
  refine ⟨J, a, r, hr, ?_⟩
  obtain ⟨hcover, hopen⟩ := (ofArrows_mem_precoverage_iff _).mp h
  apply (ofArrows_mem_precoverage_iff _).mpr
  refine ⟨fun x ↦ ?_, fun j ↦ hopen (a j)⟩
  obtain ⟨i, hi⟩ := hcover x
  exact ⟨r i, hr i ▸ hi⟩

noncomputable section

/-- The canonical factorisation of an original open immersion through a representative with
the same image.  It is the unique lift through the representative open immersion. -/
def zariskiRepresentativeLift {S : Scheme.{u}} {I : Type v} {J : Type w}
    {X : I → Scheme.{u}} (f : ∀ i, X i ⟶ S) [∀ i, IsOpenImmersion (f i)]
    (a : J → I) (r : I → J)
    (hr : ∀ i, Set.range (f i) = Set.range (f (a (r i)))) (i : I) :
    X i ⟶ X (a (r i)) :=
  IsOpenImmersion.lift (f (a (r i))) (f i) (hr i).le

@[reassoc (attr := simp)]
theorem zariskiRepresentativeLift_fac {S : Scheme.{u}} {I : Type v} {J : Type w}
    {X : I → Scheme.{u}} (f : ∀ i, X i ⟶ S) [∀ i, IsOpenImmersion (f i)]
    (a : J → I) (r : I → J)
    (hr : ∀ i, Set.range (f i) = Set.range (f (a (r i)))) (i : I) :
    zariskiRepresentativeLift f a r hr i ≫ f (a (r i)) = f i :=
  IsOpenImmersion.lift_fac _ _ _

end

end AlgebraicGeometry.Scheme
