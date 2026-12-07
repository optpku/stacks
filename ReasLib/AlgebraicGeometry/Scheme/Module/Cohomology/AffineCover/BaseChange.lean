module

public import ReasLib.AlgebraicGeometry.Scheme.Module.Cohomology.AffineCover
public import Mathlib.AlgebraicGeometry.Restrict

@[expose] public section

open AlgebraicGeometry
open CategoryTheory
open CategoryTheory.Limits
open TopologicalSpace

noncomputable section

universe u

namespace AlgebraicGeometry.Scheme.AffineOpenCover

variable {X Y : Scheme.{u}}

/-- Pullback commutes with the finite infimum used for an intersection of cover members.
The statement includes the empty intersection (`⊤`) case. -/
theorem preimage_finset_inf (f : X ⟶ Y) {ι : Type*} (U : ι → Y.Opens)
    (I : Finset ι) :
    f ⁻¹ᵁ (I.inf U) = I.inf (fun i ↦ f ⁻¹ᵁ U i) := by
  classical
  induction I using Finset.induction_on with
  | empty => simp
  | @insert i I hi ih =>
    rw [Finset.inf_insert, Finset.inf_insert, Scheme.Hom.preimage_inf, ih]

/-- The inverse images of a finite open cover form a cover with the same index type. -/
theorem isOpenCover_preimage (f : X ⟶ Y) {m : ℕ} (U : Fin m → Y.Opens)
    (hcover : IsOpenCover U) :
    IsOpenCover (fun i ↦ f ⁻¹ᵁ U i) := by
  change (⨆ i, f ⁻¹ᵁ U i) = ⊤
  rw [← f.preimage_iSup, hcover, f.preimage_top]

/-- An affine morphism pulls an affine-open finite cover back to an affine-open finite cover. -/
theorem hasCard_preimage (f : X ⟶ Y) [IsAffineHom f] {m : ℕ}
    (U : Fin m → Y.Opens) (hcover : IsOpenCover U)
    (hAffine : ∀ i, IsAffineOpen (U i)) :
    HasCard X m := by
  exact ⟨fun i ↦ f ⁻¹ᵁ U i, isOpenCover_preimage f U hcover,
    fun i ↦ (hAffine i).preimage f⟩

/-- Pulling an affine morphism back to an open target preserves affine-cover cardinality.
This is the geometric input used for every nonempty finite intersection in the
cohomological bound. -/
theorem hasCard_preimage_open_of_hasCard
    (f : X ⟶ Y) [IsAffineHom f] (V : Y.Opens) {m : ℕ}
    (hV : HasCard (V : Scheme) m) :
    HasCard ((f ⁻¹ᵁ V : X.Opens) : Scheme) m := by
  letI : IsAffineHom (morphismRestrict f V) :=
    IsZariskiLocalAtTarget.restrict (P := @IsAffineHom) (inferInstance : IsAffineHom f) V
  obtain ⟨U, hcover, hAffine⟩ := hV
  exact hasCard_preimage (morphismRestrict f V) U hcover hAffine

/-- Consequently, whenever the target intersection has a finite affine cover,
its inverse image has no larger minimal affine-cover number. -/
theorem number_preimage_open_le_of_hasCard
    (f : X ⟶ Y) [IsAffineHom f] (V : Y.Opens) {m : ℕ}
    (hV : HasCard (V : Scheme) m) :
    number ((f ⁻¹ᵁ V : X.Opens) : Scheme) ≤ m := by
  exact number_le (hasCard_preimage_open_of_hasCard f V hV)

/-- If the target open is quasi-compact, pullback does not increase its minimal
affine-cover number. -/
theorem number_preimage_open_le
    (f : X ⟶ Y) [IsAffineHom f] (V : Y.Opens)
    [CompactSpace (V : Scheme)] :
    number ((f ⁻¹ᵁ V : X.Opens) : Scheme) ≤ number (V : Scheme) := by
  exact number_le (hasCard_preimage_open_of_hasCard f V (number_hasCard (V : Scheme)))

/-- The finite-cover bound is monotone under inverse image once the intersection
cover numbers are bounded.  The quantifier over all finite sets deliberately
includes the empty intersection. -/
theorem cohomologyBound_preimage_le
    (f : X ⟶ Y) {m : ℕ} (U : Fin m → Y.Opens)
    (hnumber : ∀ I : Finset (Fin m),
      number ((f ⁻¹ᵁ (I.inf U) : X.Opens) : Scheme) ≤
        number ((I.inf U : Y.Opens) : Scheme)) :
    cohomologyBound (fun i ↦ f ⁻¹ᵁ U i) ≤ cohomologyBound U := by
  classical
  unfold cohomologyBound
  apply Finset.sup_le
  intro I hI
  apply le_trans _ (Finset.le_sup (f := fun J : Finset (Fin m) ↦
    J.card + number ((J.inf U : Y.Opens) : Scheme) - 1) (Finset.mem_univ I))
  rw [← preimage_finset_inf]
  exact Nat.sub_le_sub_right (Nat.add_le_add_left (hnumber I) I.card) 1

/-- A convenient form of the bound for finite covers whose intersections are
quasi-compact.  The empty intersection is included in the hypothesis. -/
theorem cohomologyBound_preimage_le_of_compact
    (f : X ⟶ Y) [IsAffineHom f] {m : ℕ} (U : Fin m → Y.Opens)
    (hcompact : ∀ I : Finset (Fin m),
      CompactSpace ((I.inf U : Y.Opens) : Scheme)) :
    cohomologyBound (fun i ↦ f ⁻¹ᵁ U i) ≤ cohomologyBound U := by
  apply cohomologyBound_preimage_le f U
  intro I
  letI := hcompact I
  exact number_preimage_open_le f (I.inf U)

/-- Vanishing after an affine base change, with the original finite cover
controlling the degree through the intersection-wise bound. -/
theorem globalCohomology_isZero_of_affineBaseChange
    (f : X ⟶ Y) [IsAffineHom f]
    [CompactSpace X] [QuasiSeparatedSpace X]
    {m : ℕ} (U : Fin m → Y.Opens) (hcover : IsOpenCover U)
    (hAffine : ∀ i, IsAffineOpen (U i))
    (hcompact : ∀ I : Finset (Fin m),
      CompactSpace ((I.inf U : Y.Opens) : Scheme))
    (hUseparated : ∀ i, ((f ⁻¹ᵁ U i : X.Opens) : Scheme).IsSeparated)
    (ℱ : X.Modules) [ℱ.IsQuasicoherent] (p : ℕ)
    (hp : cohomologyBound U ≤ p) :
    IsZero (((SheafOfModules.toSheaf X.ringCatSheaf).obj ℱ).H' p (⊤ : Opens X)) := by
  have hUcompact : ∀ i, CompactSpace ((f ⁻¹ᵁ U i : X.Opens) : Scheme) := by
    intro i
    exact isCompact_iff_compactSpace.mp (f.isCompact_preimage (hAffine i).isCompact)
  apply globalCohomology_isZero_of_finiteCover X
    (fun i ↦ f ⁻¹ᵁ U i) (isOpenCover_preimage f U hcover)
    hUcompact hUseparated ℱ p
  exact (cohomologyBound_preimage_le_of_compact f U hcompact).trans hp

/-- The intersection equality used by the preceding bound, exposed separately
for clients that need to transport a chosen affine cover of an intersection. -/
theorem preimage_intersection_eq (f : X ⟶ Y) {m : ℕ}
    (U : Fin m → Y.Opens) (I : Finset (Fin m)) :
    f ⁻¹ᵁ (I.inf U) = I.inf (fun i ↦ f ⁻¹ᵁ U i) :=
  preimage_finset_inf f U I

end AlgebraicGeometry.Scheme.AffineOpenCover
