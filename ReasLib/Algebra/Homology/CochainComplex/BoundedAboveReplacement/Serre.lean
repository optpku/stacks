module

public import ReasLib.Algebra.Homology.CochainComplex.BoundedAboveReplacement
public import ReasLib.CategoryTheory.ObjectProperty.Cover
public import ReasLib.Algebra.Homology.CochainComplex.Subobject.Termwise
public import ReasLib.Algebra.Homology.HomologicalComplex.CokernelAcyclic
public import Mathlib.Algebra.Homology.Embedding.CochainComplex
public import Mathlib.Algebra.Homology.Refinements
public import Mathlib.CategoryTheory.Abelian.SerreClass.Basic
public import Mathlib.Combinatorics.Quiver.ReflQuiver
import Mathlib.Tactic.CrossRefAttribute

@[expose] public section

/-!
# Bounded-Above Replacements in a Serre Subcategory

This file records the seeded subcomplex replacement used to compare a Serre
subcategory with the ambient bounded-above derived category.  The epi-lift
condition is supplied through `ObjectProperty.HasEpiLift`.
-/

open CategoryTheory
open CategoryTheory.Limits
open CategoryTheory.ObjectProperty
open HomologicalComplex

universe v u

namespace CochainComplex.Minus.TermsIn

variable {A : Type u} [Category.{v} A] [Abelian A]
variable (P : ObjectProperty A) [P.IsSerreClass] [P.HasEpiLift]

namespace SeededConstruction

omit [P.HasEpiLift] in
/-- A finite sum of subobjects belonging to a Serre class belongs to that class. -/
theorem prop_sup {X : A} (S T : Subobject X) (hS : P (S : A)) (hT : P (T : A)) :
    P ((S ⊔ T : Subobject X) : A) := by
  let f : (S : A) ⊞ (T : A) ⟶ X := biprod.desc S.arrow T.arrow
  have heq : S ⊔ T = imageSubobject f := by
    apply le_antisymm
    · apply sup_le
      · apply Subobject.le_of_factors
        simpa [f] using imageSubobject_factors_comp_self f
          (biprod.inl : (S : A) ⟶ (S : A) ⊞ (T : A))
      · apply Subobject.le_of_factors
        simpa [f] using imageSubobject_factors_comp_self f
          (biprod.inr : (T : A) ⟶ (S : A) ⊞ (T : A))
    · apply imageSubobject_le f
        (biprod.desc (Subobject.ofLE S (S ⊔ T) le_sup_left)
          (Subobject.ofLE T (S ⊔ T) le_sup_right))
      ext <;> simp [f]
  rw [heq]
  exact P.prop_of_epi (factorThruImageSubobject f) (P.prop_biprod hS hT)

/-- To restrict a map on a sum of subobjects it suffices to restrict it on both summands. -/
theorem factors_sup {X Y : A} (f : X ⟶ Y) (S T : Subobject X) (V : Subobject Y)
    (hS : V.Factors (S.arrow ≫ f)) (hT : V.Factors (T.arrow ≫ f)) :
    V.Factors ((S ⊔ T).arrow ≫ f) := by
  apply (pullback_factors_iff f V _).mp
  apply Subobject.factors_of_le _ (sup_le
    (Subobject.le_of_factors (pullback_factors f V S.arrow hS))
    (Subobject.le_of_factors (pullback_factors f V T.arrow hT)))
    (Subobject.factors_self _)

/-- A subobject contains representatives for every ambient boundary in the target subobject.
The refinement formulation makes sense in every abelian category. -/
def Fills {X Y : A} (f : X ⟶ Y) (Q : Subobject X) (S : Subobject Y) : Prop :=
  ∀ {T : A} (x : T ⟶ (S : A)) (y : T ⟶ X), x ≫ S.arrow = y ≫ f →
    ∃ (T' : A) (π : T' ⟶ T) (_ : Epi π) (z : T' ⟶ (Q : A)),
      π ≫ x ≫ S.arrow = z ≫ Q.arrow ≫ f

/-- The epi-lift condition fills exactly the relative image of a map, using a subobject
in the Serre class. Both the factorization and the boundary-lifting property are certified. -/
theorem exists_preimage {X Y : A} (f : X ⟶ Y) (S : Subobject Y) (hS : P (S : A)) :
    ∃ Q : Subobject X, P (Q : A) ∧ S.Factors (Q.arrow ≫ f) ∧ Fills f Q S := by
  let r := pullback.snd f S.arrow
  let I := imageSubobject r
  have hI : P (I : A) := P.prop_of_mono I.arrow hS
  obtain ⟨U, i, hi, he⟩ := HasEpiLift.exists_lift (P := P)
    ⟨(I : A), hI⟩ (factorThruImageSubobject r)
  letI := hi
  letI := he
  let e := i ≫ pullback.fst f S.arrow
  haveI : Mono e := mono_comp _ _
  let Q := Subobject.mk e
  let eIso : (Q : A) ≅ U.obj := Subobject.underlyingIso e
  refine ⟨Q, P.prop_of_iso eIso.symm U.property, ?_, ?_⟩
  · apply (Subobject.factors_iff _ _).mpr
    refine ⟨eIso.hom ≫ i ≫ r, ?_⟩
    change (eIso.hom ≫ i ≫ r) ≫ S.arrow = (Subobject.mk e).arrow ≫ f
    rw [← Subobject.underlyingIso_hom_comp_eq_mk e]
    simp only [eIso, e, r, Category.assoc, pullback.condition]
  · intro T x y hxy
    let k := pullback.lift y x hxy.symm
    obtain ⟨T', π, hπ, z, hz⟩ := surjective_up_to_refinements_of_epi
      (i ≫ factorThruImageSubobject r) (k ≫ factorThruImageSubobject r)
    have hx := congrArg (fun t => t ≫ I.arrow) hz
    dsimp only [I] at hx
    simp only [Category.assoc, imageSubobject_arrow_comp] at hx
    have hx' : π ≫ x = z ≫ i ≫ r := by
      simpa only [k, r, Category.assoc, pullback.lift_snd] using hx
    refine ⟨T', π, hπ, z ≫ eIso.inv, ?_⟩
    rw [← Category.assoc π x S.arrow, hx']
    change (z ≫ i ≫ r) ≫ S.arrow =
      (z ≫ eIso.inv) ≫ (Subobject.mk e).arrow ≫ f
    rw [← Subobject.underlyingIso_hom_comp_eq_mk e]
    simp [eIso, e, r, Category.assoc, pullback.condition]

/-- The cycle representatives are obtained by applying epi-lift to the canonical homology
projection. Their inclusion and their epimorphism onto homology refer to the actual complex. -/
theorem exists_cycles (K : CochainComplex A ℤ) (n : ℤ) (hH : P (K.homology n)) :
    ∃ (C : Subobject (K.X n)) (hC : C.arrow ≫ K.d n (n + 1) = 0),
      P (C : A) ∧ Epi (K.liftCycles C.arrow (n + 1) (by simp) hC ≫ K.homologyπ n) := by
  obtain ⟨Z, i, hi, he⟩ := HasEpiLift.exists_lift (P := P)
    ⟨K.homology n, hH⟩ (K.homologyπ n)
  letI := hi
  letI := he
  let e := i ≫ K.iCycles n
  haveI : Mono e := mono_comp _ _
  let C := Subobject.mk e
  let eIso : (C : A) ≅ Z.obj := Subobject.underlyingIso e
  have hC : C.arrow ≫ K.d n (n + 1) = 0 := by
    change (Subobject.mk e).arrow ≫ _ = 0
    rw [← Subobject.underlyingIso_hom_comp_eq_mk e]
    simp only [e, Category.assoc, K.iCycles_d, comp_zero]
  refine ⟨C, hC, P.prop_of_iso eIso.symm Z.property, ?_⟩
  have hlift : K.liftCycles C.arrow (n + 1) (by simp) hC = eIso.hom ≫ i := by
    apply (cancel_mono (K.iCycles n)).mp
    simp [eIso, e, C, Category.assoc]
  rw [hlift, Category.assoc]
  infer_instance

/-- Enlarge a prescribed subobject while filling all relative boundaries of the target. -/
theorem exists_step {X Y : A} (f : X ⟶ Y) (D : Subobject X) (S : Subobject Y)
    (hD : P (D : A)) (hS : P (S : A)) (hDS : S.Factors (D.arrow ≫ f)) :
    ∃ Q : Subobject X, P (Q : A) ∧ D ≤ Q ∧
      S.Factors (Q.arrow ≫ f) ∧ Fills f Q S := by
  obtain ⟨E, hE, hES, hfill⟩ := exists_preimage P f S hS
  refine ⟨D ⊔ E, prop_sup P D E hD hE, le_sup_left,
    factors_sup f D E S hDS hES, ?_⟩
  intro T x y hxy
  obtain ⟨T', π, hπ, z, hz⟩ := hfill x y hxy
  refine ⟨T', π, hπ, z ≫ Subobject.ofLE E (D ⊔ E) le_sup_right, ?_⟩
  simpa only [Category.assoc, Subobject.ofLE_arrow_assoc] using hz

/-- Descending recursion fills boundaries while keeping every term in the Serre class.
The complex and its inclusion are the existing termwise-subcomplex construction. -/
theorem exists_filling_subcomplex (a : ℤ) (K : CochainComplex A ℤ)
    (hK : K.IsStrictlyLE a) (D : ∀ n : ℤ, Subobject (K.X n))
    (hD : ∀ n : ℤ, P (D n : A))
    (hDd : ∀ n : ℤ, (D (n + 1)).Factors ((D n).arrow ≫ K.d n (n + 1))) :
    ∃ S : TermwiseSubcomplex K,
      (∀ n : ℤ, P (S.X n : A)) ∧ (∀ n : ℤ, D n ≤ S.X n) ∧
      (∀ n : ℤ, Fills (K.d n (n + 1)) (S.X n) (S.X (n + 1))) := by
  classical
  letI := hK
  let F (n : ℤ) := { S : Subobject (K.X n) // P (S : A) ∧ D n ≤ S }
  have hstep (n : ℤ) (S : F n) :
      ∃ Q : Subobject (K.X (n - 1)), P (Q : A) ∧ D (n - 1) ≤ Q ∧
        S.val.Factors (Q.arrow ≫ K.d (n - 1) n) ∧
        Fills (K.d (n - 1) n) Q S.val := by
    apply exists_step P _ _ S.val (hD (n - 1)) S.property.1
    apply Subobject.factors_of_le _ S.property.2
    have h := hDd (n - 1)
    have e : n - 1 + 1 = n := by omega
    rw [e] at h
    exact h
  choose next hnextP hnextD hnextFactors hnextFills using hstep
  let base : F a := ⟨D a, hD a, le_rfl⟩
  let step (n : ℤ) (_ : n ≤ a) (S : F n) : F (n - 1) :=
    ⟨next n S, hnextP n S, hnextD n S⟩
  let down : ∀ n : ℤ, n ≤ a → F n :=
    Int.leInductionDown (motive := fun n _ => F n) base step
  have down_pred (n : ℤ) (hn : n ≤ a) :
      (down (n - 1) (by omega)).val = next n (down n hn) := by
    exact congrArg (fun S : F (n - 1) => S.val)
      (Int.leInductionDown_sub_one (motive := fun n _ => F n) base step n hn)
  let Q (n : ℤ) : F n := if hn : n ≤ a then down n hn else ⟨D n, hD n, le_rfl⟩
  have hQ (n : ℤ) :
      (Q (n + 1)).val.Factors ((Q n).val.arrow ≫ K.d n (n + 1)) ∧
        Fills (K.d n (n + 1)) (Q n).val (Q (n + 1)).val := by
    by_cases hn : n < a
    · have hn' : n + 1 ≤ a := by omega
      have hpred := down_pred (n + 1) hn'
      have hstep' :
          (Q (n + 1)).val.Factors
            ((Q (n + 1 - 1)).val.arrow ≫ K.d (n + 1 - 1) (n + 1)) ∧
          Fills (K.d (n + 1 - 1) (n + 1)) (Q (n + 1 - 1)).val (Q (n + 1)).val := by
        dsimp only [Q]
        rw [dif_pos hn', dif_pos (by omega : n + 1 - 1 ≤ a), hpred]
        exact ⟨hnextFactors (n + 1) _, hnextFills (n + 1) _⟩
      have e : n + 1 - 1 = n := by omega
      rw [e] at hstep'
      exact hstep'
    · have hz := K.isZero_of_isStrictlyLE a (n + 1) (by omega)
      constructor
      · rw [hz.eq_of_tgt ((Q n).val.arrow ≫ K.d n (n + 1)) 0]
        exact Subobject.factors_zero
      · intro T x y hxy
        refine ⟨T, 𝟙 T, inferInstance, 0, ?_⟩
        exact hz.eq_of_tgt _ _
  have hfactors (i j : ℤ) :
      (Q j).val.Factors ((Q i).val.arrow ≫ K.d i j) := by
    by_cases hij : i + 1 = j
    · subst j
      exact (hQ i).1
    · rw [K.shape i j hij, comp_zero]
      exact Subobject.factors_zero
  let S : TermwiseSubcomplex K :=
    { X := fun n => (Q n).val
      d := fun i j => (Q j).val.factorThru _ (hfactors i j)
      comm := fun i j => (Subobject.factorThru_arrow _ _ _).symm }
  exact ⟨S, fun n => (Q n).property.1, fun n => (Q n).property.2, fun n => (hQ n).2⟩

end SeededConstruction

/-- A bounded-above complex whose homology lies in `P` admits a termwise-`P`
subcomplex with acyclic cokernel, compatibly with prescribed degreewise
subobjects in `P`. -/
@[stacks 0FCL]
theorem exists_seeded_mono_of_homology
    (a : ℤ) (K : CochainComplex A ℤ) (hK : K.IsStrictlyLE a)
    (hH : ∀ n : ℤ, P (K.homology n))
    (B : ∀ n : ℤ, Subobject (K.X n))
    (hBmem : ∀ n : ℤ, P ((B n : Subobject (K.X n)) : A))
    (hBd :
      ∀ n : ℤ,
        ∃ β : ((B n : Subobject (K.X n)) : A) ⟶
            ((B (n + 1) : Subobject (K.X (n + 1))) : A),
          (B n).arrow ≫ K.d n (n + 1) = β ≫ (B (n + 1)).arrow) :
    ∃ (Q : CochainComplex A ℤ) (α : Q ⟶ K),
      Q.IsStrictlyLE a ∧ Mono α ∧ (cokernel α).Acyclic ∧
        (∀ n : ℤ, P (Q.X n)) ∧
        (∀ n : ℤ,
          ∃ i : ((B n : Subobject (K.X n)) : A) ⟶ Q.X n,
            i ≫ α.f n = (B n).arrow) := by
  classical
  letI := hK
  choose C hCzero hCmem hCepi using fun n => SeededConstruction.exists_cycles P K n (hH n)
  let D (n : ℤ) : Subobject (K.X n) := B n ⊔ C n
  have hD (n : ℤ) : P (D n : A) := SeededConstruction.prop_sup P _ _ (hBmem n) (hCmem n)
  have hDd (n : ℤ) : (D (n + 1)).Factors ((D n).arrow ≫ K.d n (n + 1)) := by
    apply SeededConstruction.factors_sup _ _ _ _
    · apply Subobject.factors_of_le _ (show B (n + 1) ≤ D (n + 1) from le_sup_left)
      obtain ⟨β, hβ⟩ := hBd n
      exact (Subobject.factors_iff _ _).mpr ⟨β, hβ.symm⟩
    · rw [hCzero n]
      exact Subobject.factors_zero
  obtain ⟨S, hSP, hDS, hfill⟩ :=
    SeededConstruction.exists_filling_subcomplex P a K hK D hD hDd
  let Q : CochainComplex A ℤ := S.complex
  let α : Q ⟶ K := S.inclusion
  have hQ : Q.IsStrictlyLE a := by
    rw [CochainComplex.isStrictlyLE_iff]
    intro n hn
    change IsZero (S.X n : A)
    exact IsZero.of_mono (S.X n).arrow (K.isZero_of_isStrictlyLE a n hn)
  have hquasi : QuasiIso α := by
    rw [quasiIso_iff]
    intro n
    rw [quasiIsoAt_iff_isIso_homologyMap]
    haveI hm : Mono (homologyMap α n) := by
      apply (mono_homologyMap_iff_up_to_refinements α
        (n - 1) n (n + 1) (by simp) (by simp)).mpr
      intro T x hx y hy
      have hf : SeededConstruction.Fills (K.d (n - 1) (n - 1 + 1))
          (S.X (n - 1)) (S.X (n - 1 + 1)) := hfill (n - 1)
      have e : n - 1 + 1 = n := by omega
      rw [e] at hf
      obtain ⟨T', π, hπ, z, hz⟩ := hf x y hy
      refine ⟨T', π, hπ, z, ?_⟩
      change T ⟶ (S.X n : A) at x
      change π ≫ x = z ≫ S.d (n - 1) n
      apply (cancel_mono (S.X n).arrow).mp
      simpa only [Category.assoc, S.comm] using hz
    haveI he : Epi (homologyMap α n) := by
      let c : (C n : A) ⟶ (S.X n : A) :=
        Subobject.ofLE (C n) (S.X n) (le_sup_right.trans (hDS n))
      have hc : c ≫ Q.d n (n + 1) = 0 := by
        apply (cancel_mono (S.X (n + 1)).arrow).mp
        change (c ≫ S.d n (n + 1)) ≫ (S.X (n + 1)).arrow = 0 ≫ _
        rw [zero_comp, Category.assoc, ← S.comm, ← Category.assoc]
        simpa only [c, Subobject.ofLE_arrow] using hCzero n
      let γ := Q.liftCycles c (n + 1) (by simp) hc ≫ Q.homologyπ n
      have hfac : γ ≫ homologyMap α n =
          K.liftCycles (C n).arrow (n + 1) (by simp) (hCzero n) ≫ K.homologyπ n := by
        dsimp only [γ]
        rw [Category.assoc, homologyπ_naturality, ← Category.assoc,
          liftCycles_comp_cyclesMap]
        congr 1
        congr 1
        exact Subobject.ofLE_arrow _
      haveI := hCepi n
      exact epi_of_epi_fac hfac
    exact isIso_of_mono_of_epi _
  refine ⟨Q, α, hQ, S.mono_inclusion, ?_, hSP, ?_⟩
  · exact CategoryTheory.HomologicalComplex.cokernel_acyclic_of_quasiIso_of_mono
      α hquasi (fun n => inferInstanceAs (Mono (S.X n).arrow))
  · intro n
    exact ⟨Subobject.ofLE (B n) (S.X n) (le_sup_left.trans (hDS n)),
      Subobject.ofLE_arrow _⟩


end CochainComplex.Minus.TermsIn
