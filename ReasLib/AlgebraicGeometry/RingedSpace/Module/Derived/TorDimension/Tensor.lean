module

public import ReasLib.AlgebraicGeometry.RingedSpace.Module.Derived.TorDimension
import Mathlib.Tactic.CrossRefAttribute
import ReasLib.AlgebraicGeometry.RingedSpace.Module.Derived.TorDimension.FlatRepresentative
import ReasLib.AlgebraicGeometry.RingedSpace.Module.Derived.Tensor.Bifunctor.Monoidal
import ReasLib.Algebra.Homology.CochainComplex.KFlat.BoundedAbove
import ReasLib.AlgebraicGeometry.RingedSpace.Module.Derived.Grothendieck
import Lean.Elab.Tactic.Omega


@[expose] public section

/-!
# Tor-amplitude closure under derived tensor

This is the ringed-space specialization of the interval-valued Tor-amplitude predicate.  The
fixed-right derived tensor gate is explicit, so downstream statements do not rebuild a monoidal
model or a chosen resolution.
-/

open AlgebraicGeometry CategoryTheory
open CategoryTheory.Limits
open scoped CategoryTheory.DerivedCategory.DerivedTensor

open CategoryTheory.MonoidalCategory
open ComplexShape HomologicalComplex
open HomologicalComplex₂.FlatTotal

attribute [local instance] SheafOfModules.RingedSite.moduleCategoryHasMapBifunctor

noncomputable section

universe u

namespace AlgebraicGeometry.RingedSpace

variable {X : RingedSpace.{u}}
variable [DerivedCategory.DerivedTensor.Right.Has (C := Modules X)]

/-- Stacks 09J4: Tor-amplitude intervals add under the canonical derived tensor product. -/
@[stacks 09J4 "ringed-space Tor-amplitude tensor closure"]
theorem HasTorAmplitudeIn.tensor
    {K L : ModuleDerived X} {a b c d : ℤ}
    (hK : HasTorAmplitudeIn K a b) (hL : HasTorAmplitudeIn L c d) :
    HasTorAmplitudeIn (K ⊗ᴸ L) (a + c) (b + d) := sorry

/-- A single column contributes its inner degree shifted by the column index. -/
private theorem single_total_exactAt (M : CochainComplex X.Modules ℤ) (p j : ℤ)
    [HomologicalComplex₂.HasTotal
      ((CochainComplex.singleFunctor (CochainComplex X.Modules ℤ) p).obj M) (up ℤ)]
    (hM : M.ExactAt (j - p)) :
    (HomologicalComplex₂.total
      ((CochainComplex.singleFunctor (CochainComplex X.Modules ℤ) p).obj M) (up ℤ)).ExactAt j := by
  apply (HomologicalComplex.exactAt_iff_isZero_homology _ _).2
  exact hM.isZero_homology.of_iso
    (HomologicalComplex.homologyMapIso (ZeroColumn.Single.singleAtTotalIso M p) j ≪≫
      ((HomologicalComplex.homologyFunctor X.Modules (up ℤ) 0).shiftIso
        (-p) j (j - p) (by omega)).app M)

set_option backward.isDefEq.respectTransparency false in
/-- Successive canonical column tails filter a finite-column total. No bound on
the inner cochain degree is required. -/
private theorem total_exactAt_columnInterval
    (A : HomologicalComplex₂ X.Modules (up ℤ) (up ℤ)) [A.HasTotal (up ℤ)]
    (p : ℤ) (n : ℕ) (j : ℤ)
    (hA : ∀ i : ℤ, i < p ∨ p + n < i → IsZero (A.X i))
    (hcol : ∀ i : ℤ, (A.X i).ExactAt (j - i)) :
    (A.total (up ℤ)).ExactAt j := by
  induction n generalizing A p with
  | zero =>
      letI := Total.ColumnTruncation.hasTotal_of_bounds
        ((CochainComplex.singleFunctor (CochainComplex X.Modules ℤ) p).obj (A.X p))
        p p (fun i hi => isZero_single_obj_X (up ℤ) p (A.X p) i (by omega))
      exact (single_total_exactAt (A.X p) p j (hcol p)).of_iso
        (HomologicalComplex₂.total.mapIso
          (ZeroColumn.Single.singleSupportIso A p (fun i hi => hA i (by omega)))
          (up ℤ))
  | succ n ih =>
      let hA₀ : ∀ i : ℤ, i < p → IsZero (A.X i) := fun i hi => hA i (Or.inl hi)
      have htA : ∀ i : ℤ, i < p + 1 ∨ (p + 1) + n < i →
          IsZero ((Total.ColumnTruncation.obj A (p + 1)).X i) := by
        intro i hi
        exact Total.ColumnTruncation.bounds A (p + 1) p (p + ((n + 1 : ℕ) : ℤ)) hA i (by
          push_cast at *
          rcases hi with hi | hi
          · exact Or.inl hi
          · exact Or.inr (by omega))
      letI := Total.ColumnTruncation.hasTotal_of_bounds
        (Total.ColumnTruncation.obj A (p + 1)) (p + 1) ((p + 1) + n) htA
      letI : HomologicalComplex₂.HasTotal
          ((CochainComplex.singleFunctor (CochainComplex X.Modules ℤ) p).obj (A.X p))
          (up ℤ) :=
        Total.ColumnTruncation.hasTotal_of_bounds _ p p (fun i hi =>
          isZero_single_obj_X (up ℤ) p (A.X p) i (by omega))
      letI : (Total.ColumnTruncation.shortComplex A p hA₀).X₁.HasTotal (up ℤ) :=
        show (Total.ColumnTruncation.obj A (p + 1)).HasTotal (up ℤ) from inferInstance
      letI : (Total.ColumnTruncation.shortComplex A p hA₀).X₂.HasTotal (up ℤ) :=
        show A.HasTotal (up ℤ) from inferInstance
      letI : (Total.ColumnTruncation.shortComplex A p hA₀).X₃.HasTotal (up ℤ) :=
        show HomologicalComplex₂.HasTotal
          ((CochainComplex.singleFunctor (CochainComplex X.Modules ℤ) p).obj (A.X p))
          (up ℤ) from inferInstance
      have htail : ∀ i : ℤ,
          ((Total.ColumnTruncation.obj A (p + 1)).X i).ExactAt (j - i) := by
        intro i
        by_cases hi : p + 1 ≤ i
        · exact (hcol i).of_iso (Total.ColumnTruncation.activeIso A (p + 1) i hi).symm
        · apply (HomologicalComplex.exactAt_iff_isZero_homology _ _).2
          exact (HomologicalComplex.homologyFunctor X.Modules (up ℤ) (j - i)).map_isZero
            (Total.ColumnTruncation.isZero_X A (p + 1) i (by omega))
      exact (Total.ShortComplex.shortExact (Total.ColumnTruncation.shortComplex A p hA₀)
        (Total.ColumnTruncation.splitting A p hA₀)).exactAt_X₂ j
          (ih _ (p + 1) htA htail)
          (single_total_exactAt (A.X p) p j (hcol p))

set_option backward.isDefEq.respectTransparency false in
/-- A finite Tor-amplitude interval gives a local cohomology detection window for
canonical tensoring, even when the other factor is unbounded. -/
theorem HasTorAmplitudeIn.tensor_homology_isZero_of_window
    [ModuleDerived.KFlat.HomotopyTensorDescends X]
    [ModuleDerived.KFlat.TensorDescends X] [ModuleDerived.KFlat.IsLocalization X]
    {K L : ModuleDerived X} {a b j : ℤ}
    (hK : HasTorAmplitudeIn K a b)
    (hL : ∀ q ∈ Set.Icc (j - b) (j - a),
      CategoryTheory.Limits.IsZero
        ((DerivedCategory.homologyFunctor (Modules X) q).obj L)) :
    CategoryTheory.Limits.IsZero
      ((DerivedCategory.homologyFunctor (Modules X) j).obj (L ⊗ K)) := by
  obtain ⟨P, eP, hPa, hPb, hflat⟩ :=
    ModuleDerived.hasFlatRepresentativeIn_of_hasTorAmplitudeIn hK
  letI := hPa
  letI := hPb
  let M := ModuleDerived.Tensor.flatModel X L
  let eM := ModuleDerived.Tensor.flatModelIso X L
  let A := (((curriedTensor X.Modules).mapBifunctorHomologicalComplex
    (up ℤ) (up ℤ)).obj M).obj P
  have hbound (i : ℤ) (hi : i < a ∨ b < i) : IsZero (A.flip.X i) := by
    have hPi : IsZero (P.X i) := by
      rcases hi with hi | hi
      · exact P.isZero_of_isStrictlyGE a i hi
      · exact P.isZero_of_isStrictlyLE b i hi
    rw [IsZero.iff_id_eq_zero]
    apply HomologicalComplex.Hom.ext
    funext q
    exact ((tensorLeft (M.X q)).map_isZero hPi).eq_of_src _ _
  have hcol (i : ℤ) : (A.flip.X i).ExactAt (j - i) := by
    by_cases hi : a ≤ i ∧ i ≤ b
    · have hMi : M.ExactAt (j - i) := by
        apply (HomologicalComplex.exactAt_iff_isZero_homology _ _).2
        exact (hL (j - i) ⟨by omega, by omega⟩).of_iso
          (((DerivedCategory.homologyFunctorFactors X.Modules (j - i)).app M).symm ≪≫
            (DerivedCategory.homologyFunctor X.Modules (j - i)).mapIso eM)
      letI := hflat i
      let F := tensorRight (P.X i)
      letI : F.PreservesHomology := Functor.preservesHomologyOfExact F
      apply ((A.flip.X i).exactAt_iff' (j - i - 1) (j - i) (j - i + 1)
        ((up ℤ).prev_eq' (by change j - i - 1 + 1 = j - i; omega))
        ((up ℤ).next_eq' rfl)).2
      exact ((M.exactAt_iff' (j - i - 1) (j - i) (j - i + 1)
        ((up ℤ).prev_eq' (by change j - i - 1 + 1 = j - i; omega))
        ((up ℤ).next_eq' rfl)).1 hMi).map F
    · apply (HomologicalComplex.exactAt_iff_isZero_homology _ _).2
      exact (HomologicalComplex.homologyFunctor X.Modules (up ℤ) (j - i)).map_isZero
        (hbound i (by omega))
  have ht : (M ⊗ P).ExactAt j := by
    have hwidth : b ≤ a + ((b - a).toNat : ℤ) := by omega
    exact (total_exactAt_columnInterval A.flip a (b - a).toNat j
      (fun i hi => hbound i (by omega)) hcol).of_iso (A.totalFlipIso (up ℤ))
  have hPk : P.IsKFlat := hflat.isKFlat_of_boundedAbove ⟨b, hPb⟩
  let e := tensorIso eM.symm eP ≪≫
    ModuleDerived.Tensor.tensorModelIsoOfComplex X M P
      (ModuleDerived.Tensor.flatModel_isKFlat X L) hPk
  exact ht.isZero_homology.of_iso
    ((DerivedCategory.homologyFunctor X.Modules j).mapIso e ≪≫
      (DerivedCategory.homologyFunctorFactors X.Modules j).app (M ⊗ P))


end AlgebraicGeometry.RingedSpace

end
